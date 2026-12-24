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
public theorem parser_bind {α β : Type} (p : Parser α) (f : α → Parser β) :
    (p >>= f) = bindP p f :=
  rfl

@[simp]
public theorem parser_map {α β : Type} (f : α → β) (p : Parser α) :
    (f <$> p) = mapP f p :=
  rfl

@[simp]
public theorem parser_seqRight {α β : Type} (p : Parser α) (q : Parser β) :
    (p *> q) = seqRightP p q :=
  rfl

@[simp]
public theorem parser_failure {α : Type} : (failure : Parser α) = failP :=
  rfl

@[simp]
public theorem parser_orElse {α : Type} (p q : Parser α) :
    (p <|> q) = orElseP p q :=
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
public theorem mapP_comp {α β γ : Type} (g : β → γ) (f : α → β) (p : Parser α)
    (bs : List UInt8) :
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
        exact
          ih bs
            (by
              simp only [List.length_cons] at hlen; omega)
            htake'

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
    be2 bs = some (v, tail) ↔
      2 ≤ bs.length ∧ decodeBE (bs.take 2) = v ∧ tail = bs.drop 2 := by
  unfold be2 mapP take
  by_cases h : 2 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `be4` succeeding. -/
public theorem be4_eq_some (bs tail : List UInt8) (v : Nat) :
    be4 bs = some (v, tail) ↔
      4 ≤ bs.length ∧ decodeBE (bs.take 4) = v ∧ tail = bs.drop 4 := by
  unfold be4 mapP take
  by_cases h : 4 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `be8` succeeding. -/
public theorem be8_eq_some (bs tail : List UInt8) (v : Nat) :
    be8 bs = some (v, tail) ↔
      8 ≤ bs.length ∧ decodeBE (bs.take 8) = v ∧ tail = bs.drop 8 := by
  unfold be8 mapP take
  by_cases h : 8 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `le2` succeeding. -/
public theorem le2_eq_some (bs tail : List UInt8) (v : Nat) :
    le2 bs = some (v, tail) ↔
      2 ≤ bs.length ∧ decodeLE (bs.take 2) = v ∧ tail = bs.drop 2 := by
  unfold le2 mapP take
  by_cases h : 2 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `le4` succeeding. -/
public theorem le4_eq_some (bs tail : List UInt8) (v : Nat) :
    le4 bs = some (v, tail) ↔
      4 ≤ bs.length ∧ decodeLE (bs.take 4) = v ∧ tail = bs.drop 4 := by
  unfold le4 mapP take
  by_cases h : 4 ≤ bs.length <;> simp [h, eq_comm]

/-- Characterisation of `le8` succeeding. -/
public theorem le8_eq_some (bs tail : List UInt8) (v : Nat) :
    le8 bs = some (v, tail) ↔
      8 ≤ bs.length ∧ decodeLE (bs.take 8) = v ∧ tail = bs.drop 8 := by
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

/-- `framed` composes a length prefix parser with an inner parser running inside the frame. -/
public theorem framed_append {α : Type} (lenP : Parser Nat) (inner : Parser α)
    (lenBs frame tail : List UInt8) (a : α)
    (hlen : lenP (lenBs ++ frame ++ tail) = some (frame.length, frame ++ tail))
    (hinner : within frame inner = some a) :
    framed lenP inner (lenBs ++ frame ++ tail) = some (a, tail) := by
  unfold framed
  rw [hlen]
  dsimp only
  rw [take_append frame.length frame tail rfl]
  dsimp only
  rw [hinner]

/-- `lengthPrefixed maxLen` inverts `fmtLengthPrefixed` when length fits in `maxLen` and 32 bits. -/
public theorem lengthPrefixed_fmt (maxLen : Nat) (payload tail : List UInt8)
    (hmax : payload.length ≤ maxLen) (hlt : payload.length < 2 ^ 32) :
    lengthPrefixed maxLen (fmtLengthPrefixed payload ++ tail) = some (payload, tail) := by
  unfold lengthPrefixed fmtLengthPrefixed
  apply framed_append
  · simp only [bindP, seqRightP, guardP, pureP, List.append_assoc]
    rw [be4_encode payload.length hlt (payload ++ tail)]
    simp [hmax]
  · rw [within_some]
    rfl

/-- Characterisation of `lengthPrefixed` succeeding. -/
public theorem lengthPrefixed_eq_some (maxLen : Nat) (bs payload tail : List UInt8) :
    lengthPrefixed maxLen bs = some (payload, tail) ↔
      ∃ n afterLen,
        be4 bs = some (n, afterLen) ∧
          n ≤ maxLen ∧
          n ≤ afterLen.length ∧ payload = afterLen.take n ∧ tail = afterLen.drop n := by
  unfold lengthPrefixed framed bindP seqRightP guardP pureP within rest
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
public theorem takeLine_lf (maxLen : Nat) (line : List UInt8)
    (h : (line ++ [0x0a]).length ≤ maxLen)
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

/-- Characterisation of `takeLine` succeeding. -/
public theorem takeLine_eq_some (maxLen : Nat) (bs line : List UInt8) (hlen : bs.length ≤ maxLen)
    (hpos : 1 ≤ bs.length) (hlf : bs[bs.length - 1]? = some 0x0a)
    (hline :
      if 2 ≤ bs.length ∧ bs[bs.length - 2]? = some 0x0d then line = bs.take (bs.length - 2)
      else line = bs.take (bs.length - 1)) :
    takeLine maxLen bs = some (line, []) := by
  unfold takeLine
  rw [ite_eq_left hlen, ite_eq_left ⟨hpos, hlf⟩]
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
    exact ⟨fun ⟨h1, h2⟩ => ⟨hall, h1.symm, h2.symm⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  · have hnot : ¬(∀ b ∈ bs, p b = true) := fun hall => h ((List.all_eq_true).mpr hall)
    simp [h, hnot]

end Millipede.Lib.Parser
