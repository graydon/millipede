module

public import Millipede.Meta

/-!
# Safe relative POSIX paths

This module defines a Level-2 domain model (`SafeRelPath`) and pure specification for normalized
safe relative POSIX paths over byte lists, together with verified executable implementations over
slices.

A safe relative path is either empty (`[]`, representing the current directory) or a slash-delimited
sequence of non-empty segments where no segment contains a NUL byte (`0x00`) or `'/'` (`0x2F`) and
no segment is `"."` or `".."`. Absolute paths (leading `'/'`), trailing slashes, empty segments
(`"//"`), embedded NUL bytes, and dot or dot-dot traversal segments are all rejected.

The pure specification provides `isSafeSegmentSpec`, `parseRelPathSpec`, `isSafeRelPathSpec`,
`joinRelPathSpec`, `parentRelPathSpec`, `basenameSpec`, and `hasExtensionSpec`, together with
round-trip, canonicality, monoid, and security theorems. The verified executable functions are
`isSafeSegment`, `isSafeRelPath`, `basenameSpan`, `parentSpan`, `joinRelPath`, and `hasExtension`,
each proved to refine its pure specification in both the acceptance and rejection directions.
-/

set_option experimental.vcgen true
set_option mp.autoProve false

namespace Millipede.Lib.Path

open Millipede

/-! ## Byte constants and span representation -/

/-- ASCII NUL byte (`0x00`), forbidden in POSIX pathnames. -/
public abbrev nulByte : UInt8 := 0x00
/-- ASCII forward slash (`'/'`, `0x2F`), the POSIX path separator. -/
public abbrev slashByte : UInt8 := 0x2F
/-- ASCII full stop (`'.'`, `0x2E`), used in `"."`, `".."`, and file extensions. -/
public abbrev dotByte : UInt8 := 0x2E

/-- A half-open byte span `[start, start + len)` within a path slice. This is data. -/
public structure PathSpan where
  /-- Starting byte offset within the path slice. -/
  start : usize
  /-- Length of the span in bytes. -/
  len : usize
  deriving Data

/-! ## Pure path specification -/

/-- Whether `seg` is a valid single relative path segment: non-empty, free of NUL and `'/'`, and
neither `"."` nor `".."`. -/
@[expose] public def isSafeSegmentSpec (seg : List UInt8) : Bool :=
  !seg.isEmpty &&
    seg.all (fun b => b != nulByte && b != slashByte) &&
    seg != [dotByte] &&
    seg != [dotByte, dotByte]

/-- Accumulator helper for `splitOnSlash`. -/
@[expose] public def splitOnSlashAux (cur : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [cur.reverse]
  | b :: rest =>
    if b == slashByte then
      cur.reverse :: splitOnSlashAux [] rest
    else
      splitOnSlashAux (b :: cur) rest

/-- Split a byte list on every `'/'` (`0x2F`) byte, preserving empty segments. -/
@[expose] public def splitOnSlash (bs : List UInt8) : List (List UInt8) :=
  splitOnSlashAux [] bs

/-- Format a list of path segments by joining them with `'/'` (`0x2F`). -/
@[expose] public def formatSegments : List (List UInt8) → List UInt8
  | [] => []
  | [seg] => seg
  | seg :: rest => seg ++ slashByte :: formatSegments rest

/-- Parse a byte list into its normalized list of safe relative path segments, or `none` if the
input violates any safe relative path invariant. -/
@[expose] public def parseRelPathSpec : List UInt8 → Option (List (List UInt8))
  | [] => some []
  | b :: rest =>
    let segs := splitOnSlash (b :: rest)
    if segs.all isSafeSegmentSpec then some segs else none

/-- Whether `bs` is a normalized safe relative POSIX path. -/
@[expose] public def isSafeRelPathSpec (bs : List UInt8) : Bool :=
  (parseRelPathSpec bs).isSome

/-- Join two safe relative paths, returning `none` if either input is not a safe relative path. -/
@[expose] public def joinRelPathSpec (a b : List UInt8) : Option (List UInt8) :=
  match parseRelPathSpec a, parseRelPathSpec b with
  | some segsA, some segsB => some (formatSegments (segsA ++ segsB))
  | _, _ => none

/-- Return the parent directory of a non-empty safe relative path (`[]` for a single-segment path),
or `none` if `bs` is empty or unsafe. -/
@[expose] public def parentRelPathSpec (bs : List UInt8) : Option (List UInt8) :=
  match parseRelPathSpec bs with
  | some segs => if segs.isEmpty then none else some (formatSegments segs.dropLast)
  | none => none

/-- Return the final path segment (basename) of a non-empty safe relative path, or `none` if `bs`
is empty or unsafe. -/
@[expose] public def basenameSpec (bs : List UInt8) : Option (List UInt8) :=
  match parseRelPathSpec bs with
  | some segs => segs.getLast?
  | none => none

/-- Whether `ext` is a valid file extension: non-empty and free of NUL, `'/'`, and `'.'`. -/
@[expose] public def isValidExtSpec (ext : List UInt8) : Bool :=
  !ext.isEmpty && ext.all (fun b => b != nulByte && b != slashByte && b != dotByte)

/-- Whether `path` is a non-empty safe relative path whose basename ends with `'.'` followed by the
valid extension `ext`, with at least one byte before the separating `'.'`. -/
@[expose] public def hasExtensionSpec (path ext : List UInt8) : Bool :=
  if !isValidExtSpec ext then
    false
  else
    match basenameSpec path with
    | none => false
    | some base =>
      if base.length ≤ ext.length + 1 then
        false
      else
        base[base.length - ext.length - 1]? == some dotByte &&
          base.drop (base.length - ext.length) == ext

/-- Predicate stating that `bs` contains a `"."` segment when split on `'/'`. -/
@[expose] public def hasDotSegment (bs : List UInt8) : Prop :=
  [dotByte] ∈ splitOnSlash bs

/-- Predicate stating that `bs` contains a `".."` traversal segment when split on `'/'`. -/
@[expose] public def hasDotDotSegment (bs : List UInt8) : Prop :=
  [dotByte, dotByte] ∈ splitOnSlash bs

/-! ## Level-2 domain model: `SafeRelPath` -/

/-- A normalized safe relative POSIX path represented by its validated segment list. -/
public structure SafeRelPath where
  /-- The path segments, in order from root-relative parent to leaf. -/
  segments : List (List UInt8)
  /-- Every segment satisfies `isSafeSegmentSpec`. -/
  valid : ∀ seg ∈ segments, isSafeSegmentSpec seg = true

/-- The empty safe relative path (zero segments). -/
@[expose] public def SafeRelPath.empty : SafeRelPath :=
  ⟨[], fun _ h => by cases h⟩

/-- Serialize a `SafeRelPath` to its canonical POSIX byte representation. -/
@[expose] public def SafeRelPath.toBytes (p : SafeRelPath) : List UInt8 :=
  formatSegments p.segments

/-- Parse a byte sequence into a `SafeRelPath`, returning `none` if unsafe or non-canonical. -/
@[expose] public def SafeRelPath.parse (bs : List UInt8) : Option SafeRelPath :=
  match h : parseRelPathSpec bs with
  | none => none
  | some segs =>
    some ⟨segs, by
      cases bs with
      | nil =>
        simp [parseRelPathSpec] at h; subst h; intro _ hm; cases hm
      | cons b rest =>
        simp only [parseRelPathSpec] at h
        split at h
        · rename_i hall
          injection h with h; subst h
          exact fun seg hm => List.all_eq_true.mp hall seg hm
        · cases h⟩

/-- Concatenate two safe relative paths. -/
@[expose] public def SafeRelPath.join (a b : SafeRelPath) : SafeRelPath :=
  ⟨a.segments ++ b.segments, fun seg hm => by
    rcases List.mem_append.mp hm with ha | hb
    · exact a.valid seg ha
    · exact b.valid seg hb⟩

/-- Extensionality for `SafeRelPath` on the underlying segment list. -/
public theorem SafeRelPath.ext {a b : SafeRelPath} (h : a.segments = b.segments) : a = b := by
  cases a; cases b; cases h; rfl

/-- `SafeRelPath.join` is associative. -/
public theorem SafeRelPath.join_assoc (a b c : SafeRelPath) :
    (a.join b).join c = a.join (b.join c) := by
  apply SafeRelPath.ext; simp [SafeRelPath.join, List.append_assoc]

/-- `SafeRelPath.empty` is a left identity for `SafeRelPath.join`. -/
public theorem SafeRelPath.join_empty_left (a : SafeRelPath) :
    SafeRelPath.empty.join a = a := by
  apply SafeRelPath.ext; simp [SafeRelPath.empty, SafeRelPath.join]

/-- `SafeRelPath.empty` is a right identity for `SafeRelPath.join`. -/
public theorem SafeRelPath.join_empty_right (a : SafeRelPath) :
    a.join SafeRelPath.empty = a := by
  apply SafeRelPath.ext; simp [SafeRelPath.empty, SafeRelPath.join]

/-! ## Pure specification lemmas and security properties -/

private theorem splitOnSlashAux_ne_nil (cur bs : List UInt8) :
    splitOnSlashAux cur bs ≠ [] := by
  induction bs generalizing cur with
  | nil => simp [splitOnSlashAux]
  | cons b rest ih =>
    simp only [splitOnSlashAux]
    split
    · simp
    · exact ih (b :: cur)

private theorem formatSegments_splitOnSlashAux (cur bs : List UInt8) :
    formatSegments (splitOnSlashAux cur bs) = cur.reverse ++ bs := by
  induction bs generalizing cur with
  | nil => simp [splitOnSlashAux, formatSegments]
  | cons b rest ih =>
    simp only [splitOnSlashAux]
    split
    · rename_i hslash
      have hbeq : b = slashByte := beq_iff_eq.mp hslash
      have hne := splitOnSlashAux_ne_nil [] rest
      cases hs : splitOnSlashAux [] rest with
      | nil => exact absurd hs hne
      | cons s ss =>
        have hfmt := ih []
        rw [hs, List.reverse_nil, List.nil_append] at hfmt
        simp only [formatSegments, hfmt, hbeq]
    · rw [ih (b :: cur)]
      simp [List.reverse_cons, List.append_assoc]

private theorem formatSegments_splitOnSlash (bs : List UInt8) :
    formatSegments (splitOnSlash bs) = bs := by
  simpa [splitOnSlash] using formatSegments_splitOnSlashAux [] bs

private theorem splitOnSlashAux_no_slash (cur bs : List UInt8)
    (hno : ∀ b ∈ bs, b ≠ slashByte) :
    splitOnSlashAux cur bs = [cur.reverse ++ bs] := by
  induction bs generalizing cur with
  | nil => simp [splitOnSlashAux]
  | cons b rest ih =>
    have hb : b ≠ slashByte := hno b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x ≠ slashByte := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    simp only [splitOnSlashAux, beq_iff_eq, hb, ↓reduceIte]
    rw [ih (b :: cur) hrest]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitOnSlashAux_append_slash (cur seg rest : List UInt8)
    (hno : ∀ b ∈ seg, b ≠ slashByte) :
    splitOnSlashAux cur (seg ++ slashByte :: rest) =
      (cur.reverse ++ seg) :: splitOnSlashAux [] rest := by
  induction seg generalizing cur with
  | nil => simp [splitOnSlashAux]
  | cons b seg' ih =>
    have hb : b ≠ slashByte := hno b (List.mem_cons_self ..)
    have hrest : ∀ x ∈ seg', x ≠ slashByte := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append, splitOnSlashAux, beq_iff_eq, hb, ↓reduceIte]
    rw [ih (b :: cur) hrest]
    simp [List.reverse_cons, List.append_assoc]

private theorem isSafeSegmentSpec_facts {seg : List UInt8} (h : isSafeSegmentSpec seg = true) :
    seg ≠ [] ∧ (∀ b ∈ seg, b ≠ nulByte ∧ b ≠ slashByte) ∧
      seg ≠ [dotByte] ∧ seg ≠ [dotByte, dotByte] := by
  unfold isSafeSegmentSpec at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem splitOnSlash_formatSegments (segs : List (List UInt8))
    (hne : segs ≠ []) (hvalid : ∀ seg ∈ segs, isSafeSegmentSpec seg = true) :
    splitOnSlash (formatSegments segs) = segs := by
  induction segs with
  | nil => exact absurd rfl hne
  | cons seg rest ih =>
    have hseg := isSafeSegmentSpec_facts (hvalid seg (List.mem_cons_self ..))
    have hno : ∀ b ∈ seg, b ≠ slashByte := fun b hb => (hseg.2.1 b hb).2
    cases rest with
    | nil =>
      simp only [formatSegments, splitOnSlash]
      rw [splitOnSlashAux_no_slash [] seg hno]
      simp
    | cons seg2 rest2 =>
      simp only [formatSegments, splitOnSlash]
      rw [splitOnSlashAux_append_slash [] seg _ hno]
      simp only [List.reverse_nil, List.nil_append]
      congr 1
      exact ih (by simp) (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))

private theorem formatSegments_ne_nil {segs : List (List UInt8)}
    (hne : segs ≠ []) (hvalid : ∀ seg ∈ segs, isSafeSegmentSpec seg = true) :
    formatSegments segs ≠ [] := by
  cases segs with
  | nil => exact absurd rfl hne
  | cons seg rest =>
    have hseg := (isSafeSegmentSpec_facts (hvalid seg (List.mem_cons_self ..))).1
    cases rest with
    | nil => simpa [formatSegments] using hseg
    | cons seg2 rest2 =>
      simp only [formatSegments, ne_eq, List.append_eq_nil_iff, List.cons_ne_nil, and_false,
        not_false_eq_true]

/-- Round-trip: formatting a list of valid segments and parsing it recovers the exact segment list. -/
public theorem parseRelPathSpec_formatSegments (segs : List (List UInt8))
    (hvalid : ∀ seg ∈ segs, isSafeSegmentSpec seg = true) :
    parseRelPathSpec (formatSegments segs) = some segs := by
  cases segs with
  | nil => rfl
  | cons seg rest =>
    have hne : formatSegments (seg :: rest) ≠ [] := formatSegments_ne_nil (by simp) hvalid
    cases hfmt : formatSegments (seg :: rest) with
    | nil => exact absurd hfmt hne
    | cons b bs =>
      have hsplit : splitOnSlash (b :: bs) = seg :: rest := by
        rw [← hfmt]; exact splitOnSlash_formatSegments (seg :: rest) (by simp) hvalid
      have hall : (seg :: rest).all isSafeSegmentSpec = true := List.all_eq_true.mpr hvalid
      simp [parseRelPathSpec, hsplit, hall]

/-- Canonicality: formatting the segments parsed from `bs` reproduces `bs` identically. -/
public theorem formatSegments_parseRelPathSpec {bs : List UInt8} {segs : List (List UInt8)}
    (h : parseRelPathSpec bs = some segs) :
    formatSegments segs = bs := by
  cases bs with
  | nil => simp [parseRelPathSpec] at h; subst h; rfl
  | cons b rest =>
    simp only [parseRelPathSpec] at h
    split at h
    · injection h with h; subst h
      exact formatSegments_splitOnSlash (b :: rest)
    · cases h

/-- Every segment produced by `parseRelPathSpec` satisfies `isSafeSegmentSpec`. -/
public theorem parseRelPathSpec_valid {bs : List UInt8} {segs : List (List UInt8)}
    (h : parseRelPathSpec bs = some segs) :
    ∀ seg ∈ segs, isSafeSegmentSpec seg = true := by
  cases bs with
  | nil => simp [parseRelPathSpec] at h; subst h; intro _ hm; cases hm
  | cons b rest =>
    simp only [parseRelPathSpec] at h
    split at h
    · rename_i hall
      injection h with h; subst h
      exact fun seg hm => List.all_eq_true.mp hall seg hm
    · cases h

/-- Round-trip on `SafeRelPath`: parsing `p.toBytes` returns `some p`. -/
public theorem SafeRelPath.parse_toBytes (p : SafeRelPath) :
    SafeRelPath.parse p.toBytes = some p := by
  unfold SafeRelPath.parse SafeRelPath.toBytes
  have hp := parseRelPathSpec_formatSegments p.segments p.valid
  split
  · rename_i h; rw [hp] at h; cases h
  · rename_i segs h
    rw [hp] at h; injection h with h
    congr 1; exact SafeRelPath.ext h.symm

/-- Canonicality on `SafeRelPath`: if `bs` parses to `p`, then `p.toBytes = bs`. -/
public theorem SafeRelPath.toBytes_of_parse {bs : List UInt8} {p : SafeRelPath}
    (h : SafeRelPath.parse bs = some p) : p.toBytes = bs := by
  unfold SafeRelPath.parse at h
  split at h
  · cases h
  · rename_i segs hp
    injection h with h; subst h
    exact formatSegments_parseRelPathSpec hp

/-- Injectivity / non-malleability of `SafeRelPath.toBytes`. -/
public theorem SafeRelPath.toBytes_injective {a b : SafeRelPath} (h : a.toBytes = b.toBytes) :
    a = b := by
  have h1 := SafeRelPath.parse_toBytes a
  have h2 := SafeRelPath.parse_toBytes b
  rw [h, h2] at h1
  injection h1 with h1
  exact h1.symm

private theorem mem_formatSegments_mem {b : UInt8} {segs : List (List UInt8)}
    (hm : b ∈ formatSegments segs) :
    b = slashByte ∨ ∃ seg ∈ segs, b ∈ seg := by
  induction segs with
  | nil => simp [formatSegments] at hm
  | cons seg rest ih =>
    cases rest with
    | nil =>
      simp only [formatSegments] at hm
      exact Or.inr ⟨seg, List.mem_cons_self .., hm⟩
    | cons seg2 rest2 =>
      simp only [formatSegments, List.mem_append, List.mem_cons] at hm
      rcases hm with hseg | rfl | hrest
      · exact Or.inr ⟨seg, List.mem_cons_self .., hseg⟩
      · exact Or.inl rfl
      · rcases ih hrest with rfl | ⟨s, hs, hbs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hbs⟩

private theorem head_formatSegments_ne_slash {segs : List (List UInt8)}
    (hvalid : ∀ seg ∈ segs, isSafeSegmentSpec seg = true) :
    (formatSegments segs).head? ≠ some slashByte := by
  cases segs with
  | nil => simp [formatSegments]
  | cons seg rest =>
    have hseg := isSafeSegmentSpec_facts (hvalid seg (List.mem_cons_self ..))
    cases seg with
    | nil => exact absurd rfl hseg.1
    | cons c cs =>
      have hc : c ≠ slashByte := (hseg.2.1 c (List.mem_cons_self ..)).2
      cases rest with
      | nil => simp [formatSegments, hc]
      | cons _ _ => simp [formatSegments, hc]

private theorem getLast?_append_cons {α : Type} (a b : List α) (x : α) (hb : b ≠ []) :
    (a ++ x :: b).getLast? = b.getLast? := by
  induction a with
  | nil => simp [List.getLast?_cons_of_ne_nil hb]
  | cons y ys ih =>
    simp only [List.cons_append]
    rw [List.getLast?_cons_of_ne_nil (by simp), ih]

private theorem getLast_formatSegments_ne_slash {segs : List (List UInt8)}
    (hvalid : ∀ seg ∈ segs, isSafeSegmentSpec seg = true) :
    (formatSegments segs).getLast? ≠ some slashByte := by
  induction segs with
  | nil => simp [formatSegments]
  | cons seg rest ih =>
    have hseg := isSafeSegmentSpec_facts (hvalid seg (List.mem_cons_self ..))
    cases rest with
    | nil =>
      simp only [formatSegments]
      cases hgl : seg.getLast? with
      | none => simp
      | some c =>
        have hc : c ∈ seg := List.mem_of_getLast? hgl
        have hns : c ≠ slashByte := (hseg.2.1 c hc).2
        simp [hns]
    | cons seg2 rest2 =>
      have hne : formatSegments (seg2 :: rest2) ≠ [] :=
        formatSegments_ne_nil (by simp) (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))
      simp only [formatSegments]
      rw [getLast?_append_cons _ _ _ hne]
      exact ih (fun s hs => hvalid s (List.mem_cons_of_mem _ hs))

/-- Core security invariant: every safe relative path contains no NUL byte, has neither a leading
nor trailing `'/'`, and contains neither `".."` nor `"."` segments. -/
public theorem isSafeRelPathSpec_security {bs : List UInt8} (h : isSafeRelPathSpec bs = true) :
    nulByte ∉ bs ∧ bs.head? ≠ some slashByte ∧ bs.getLast? ≠ some slashByte ∧
      ¬ hasDotDotSegment bs ∧ ¬ hasDotSegment bs := by
  unfold isSafeRelPathSpec at h
  cases hp : parseRelPathSpec bs with
  | none => simp [hp] at h
  | some segs =>
    have hfmt := formatSegments_parseRelPathSpec hp
    have hvalid := parseRelPathSpec_valid hp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hnul
      rw [← hfmt] at hnul
      rcases mem_formatSegments_mem hnul with heq | ⟨seg, hseg, hmem⟩
      · exact absurd heq (by decide)
      · exact ((isSafeSegmentSpec_facts (hvalid seg hseg)).2.1 nulByte hmem).1 rfl
    · rw [← hfmt]; exact head_formatSegments_ne_slash hvalid
    · rw [← hfmt]; exact getLast_formatSegments_ne_slash hvalid
    · intro hdd
      cases bs with
      | nil => simp [hasDotDotSegment, splitOnSlash, splitOnSlashAux] at hdd
      | cons b rest =>
        simp only [parseRelPathSpec] at hp
        split at hp
        · injection hp with hp; subst hp
          exact (isSafeSegmentSpec_facts (hvalid _ hdd)).2.2.2 rfl
        · cases hp
    · intro hd
      cases bs with
      | nil => simp [hasDotSegment, splitOnSlash, splitOnSlashAux] at hd
      | cons b rest =>
        simp only [parseRelPathSpec] at hp
        split at hp
        · injection hp with hp; subst hp
          exact (isSafeSegmentSpec_facts (hvalid _ hd)).2.2.1 rfl
        · cases hp

private theorem formatSegments_append (a b : List (List UInt8)) (ha : a ≠ []) (hb : b ≠ []) :
    formatSegments (a ++ b) = formatSegments a ++ slashByte :: formatSegments b := by
  induction a with
  | nil => exact absurd rfl ha
  | cons s rest ih =>
    cases rest with
    | nil =>
      cases b with
      | nil => exact absurd rfl hb
      | cons _ _ => simp [formatSegments]
    | cons s2 rest2 =>
      simp only [List.cons_append, formatSegments]
      rw [← List.cons_append, ih (by simp)]
      simp [List.append_assoc]

/-- Direct byte-level characterization of `joinRelPathSpec`. -/
public theorem joinRelPathSpec_eq (a b : List UInt8) :
    joinRelPathSpec a b =
      if isSafeRelPathSpec a && isSafeRelPathSpec b then
        some (if a.isEmpty then b else if b.isEmpty then a else a ++ slashByte :: b)
      else
        none := by
  unfold joinRelPathSpec isSafeRelPathSpec
  cases ha : parseRelPathSpec a with
  | none => simp
  | some segsA =>
    cases hb : parseRelPathSpec b with
    | none => simp
    | some segsB =>
      have hfmtA := formatSegments_parseRelPathSpec ha
      have hfmtB := formatSegments_parseRelPathSpec hb
      have hvalA := parseRelPathSpec_valid ha
      have hvalB := parseRelPathSpec_valid hb
      simp only [Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq]
      cases segsA with
      | nil =>
        simp [formatSegments] at hfmtA; subst hfmtA
        simp [hfmtB]
      | cons sA rA =>
        have haNe : a ≠ [] := by rw [← hfmtA]; exact formatSegments_ne_nil (by simp) hvalA
        have haEmpty : a.isEmpty = false := List.isEmpty_eq_false_iff.mpr haNe
        simp only [haEmpty, Bool.false_eq_true, ↓reduceIte]
        cases segsB with
        | nil =>
          simp [formatSegments] at hfmtB; subst hfmtB
          simp [hfmtA]
        | cons sB rB =>
          have hbNe : b ≠ [] := by rw [← hfmtB]; exact formatSegments_ne_nil (by simp) hvalB
          have hbEmpty : b.isEmpty = false := List.isEmpty_eq_false_iff.mpr hbNe
          simp only [hbEmpty, Bool.false_eq_true, ↓reduceIte]
          rw [formatSegments_append _ _ (by simp) (by simp), hfmtA, hfmtB]

/-- Every output of `joinRelPathSpec` is itself a safe relative path. -/
public theorem joinRelPathSpec_safe {a b out : List UInt8} (h : joinRelPathSpec a b = some out) :
    isSafeRelPathSpec out = true := by
  unfold joinRelPathSpec at h
  cases ha : parseRelPathSpec a with
  | none => simp [ha] at h
  | some segsA =>
    cases hb : parseRelPathSpec b with
    | none => simp [ha, hb] at h
    | some segsB =>
      simp only [ha, hb, Option.some.injEq] at h; subst h
      have hval : ∀ seg ∈ segsA ++ segsB, isSafeSegmentSpec seg = true := fun seg hm => by
        rcases List.mem_append.mp hm with h1 | h2
        · exact parseRelPathSpec_valid ha seg h1
        · exact parseRelPathSpec_valid hb seg h2
      simp [isSafeRelPathSpec, parseRelPathSpec_formatSegments _ hval]

private theorem mem_of_mem_dropLast {α : Type} {x : α} {l : List α} (h : x ∈ l.dropLast) :
    x ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b u =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b u)] at h
      rcases List.mem_cons.mp h with rfl | ht
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih ht)

private theorem dropLast_append_getLast_eq {α : Type} {l : List α} (h : l ≠ []) :
    l.dropLast ++ [l.getLast h] = l := by
  induction l with
  | nil => exact absurd rfl h
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b u =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b u), List.cons_append,
        List.getLast_cons (List.cons_ne_nil b u)]
      congr 1
      exact ih (List.cons_ne_nil b u)

/-- Every output of `parentRelPathSpec` is a safe relative path. -/
public theorem parentRelPathSpec_safe {bs out : List UInt8}
    (h : parentRelPathSpec bs = some out) : isSafeRelPathSpec out = true := by
  unfold parentRelPathSpec at h
  cases hp : parseRelPathSpec bs with
  | none => simp [hp] at h
  | some segs =>
    simp only [hp] at h
    split at h
    · cases h
    · injection h with h; subst h
      have hval : ∀ seg ∈ segs.dropLast, isSafeSegmentSpec seg = true := fun seg hm =>
        parseRelPathSpec_valid hp seg (mem_of_mem_dropLast hm)
      simp [isSafeRelPathSpec, parseRelPathSpec_formatSegments _ hval]

/-- Every output of `basenameSpec` is a valid path segment. -/
public theorem basenameSpec_safe {bs seg : List UInt8} (h : basenameSpec bs = some seg) :
    isSafeSegmentSpec seg = true := by
  unfold basenameSpec at h
  cases hp : parseRelPathSpec bs with
  | none => simp [hp] at h
  | some segs =>
    simp only [hp] at h
    exact parseRelPathSpec_valid hp seg (List.mem_of_getLast? h)

/-- Joining the parent and basename of a non-empty safe relative path recovers the original path. -/
public theorem join_parent_basename {bs p b : List UInt8}
    (hp : parentRelPathSpec bs = some p) (hb : basenameSpec bs = some b) :
    joinRelPathSpec p b = some bs := by
  unfold parentRelPathSpec at hp
  unfold basenameSpec at hb
  cases hparse : parseRelPathSpec bs with
  | none => simp [hparse] at hp
  | some segs =>
    simp only [hparse] at hp hb
    have hval := parseRelPathSpec_valid hparse
    have hfmt := formatSegments_parseRelPathSpec hparse
    split at hp
    · cases hp
    · rename_i hne
      injection hp with hp; subst hp
      have hne' : segs ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hne)
      have hvalDrop : ∀ s ∈ segs.dropLast, isSafeSegmentSpec s = true := fun s hs =>
        hval s (mem_of_mem_dropLast hs)
      have hvalLast : ∀ s ∈ [b], isSafeSegmentSpec s = true := fun s hs => by
        simp only [List.mem_singleton] at hs; subst hs
        exact hval _ (List.mem_of_getLast? hb)
      have hsplit : segs.dropLast ++ [b] = segs := by
        have hgl : segs.getLast hne' = b := by
          rw [List.getLast?_eq_some_getLast hne'] at hb; exact Option.some.inj hb
        rw [← hgl, dropLast_append_getLast_eq hne']
      unfold joinRelPathSpec
      rw [parseRelPathSpec_formatSegments _ hvalDrop,
        show b = formatSegments [b] from rfl,
        parseRelPathSpec_formatSegments [b] hvalLast]
      dsimp only
      rw [hsplit, hfmt]

/-! ## Single-pass DFA equivalence for `isSafeRelPath` -/

/-- One step of the 4-state path validation DFA.
State `0`: empty segment (start of path or immediately after `'/'`).
State `1`: segment is currently `"."`.
State `2`: segment is currently `".."`.
State `3`: segment is non-empty and neither `"."` nor `".."`. -/
private def pathDfaStep (st : Bool × UInt8) (b : UInt8) : Bool × UInt8 :=
  if b == nulByte then
    (false, st.2)
  else if b == slashByte then
    (st.1 && (st.2 == 3), 0)
  else if b == dotByte then
    if st.2 == 0 then (st.1, 1)
    else if st.2 == 1 then (st.1, 2)
    else (st.1, 3)
  else
    (st.1, 3)

private def pathDfaRun (bs : List UInt8) : Bool × UInt8 :=
  bs.foldl pathDfaStep (true, 0)

private def segStateOf (seg : List UInt8) : UInt8 :=
  if seg.isEmpty then 0
  else if seg == [dotByte] then 1
  else if seg == [dotByte, dotByte] then 2
  else 3

private theorem segStateOf_eq_3_iff (seg : List UInt8)
    (hno : ∀ b ∈ seg, b ≠ nulByte ∧ b ≠ slashByte) :
    (segStateOf seg == 3) = isSafeSegmentSpec seg := by
  unfold segStateOf isSafeSegmentSpec
  have hall : seg.all (fun b => b != nulByte && b != slashByte) = true :=
    List.all_eq_true.mpr fun b hb => by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact hno b hb
  rw [hall, Bool.and_true]
  by_cases he : seg.isEmpty = true
  · simp [he]
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
    by_cases h1 : (seg == [dotByte]) = true
    · have : seg = [dotByte] := beq_iff_eq.mp h1
      subst this; decide
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (seg == [dotByte, dotByte]) = true
      · have : seg = [dotByte, dotByte] := beq_iff_eq.mp h2
        subst this; decide
      · have hn1 : seg ≠ [dotByte] := fun h => h1 (beq_iff_eq.mpr h)
        have hn2 : seg ≠ [dotByte, dotByte] := fun h => h2 (beq_iff_eq.mpr h)
        simp [h2, hn1, hn2]

private theorem segStateOf_append_byte (seg : List UInt8) (b : UInt8) :
    segStateOf (seg ++ [b]) =
      if b == dotByte then
        if segStateOf seg == 0 then 1
        else if segStateOf seg == 1 then 2
        else 3
      else 3 := by
  by_cases hb : b = dotByte
  · subst hb
    cases seg with
    | nil => decide
    | cons x xs =>
      cases xs with
      | nil =>
        by_cases hx : x = dotByte
        · subst hx; decide
        · have hx' : ¬ ([x] == [dotByte]) = true := by simp [hx]
          simp [segStateOf, hx, hx']
      | cons y ys =>
        cases ys with
        | nil =>
          by_cases hxy : x = dotByte ∧ y = dotByte
          · rcases hxy with ⟨rfl, rfl⟩; decide
          · simp [segStateOf, hxy]
        | cons z zs => simp [segStateOf]
  · have hne1 : seg ++ [b] ≠ [dotByte] := by
      intro h
      cases seg with
      | nil => simp [hb] at h
      | cons _ t => cases t <;> simp at h
    have hne2 : seg ++ [b] ≠ [dotByte, dotByte] := by
      intro h
      cases seg with
      | nil => simp at h
      | cons _ t =>
        cases t with
        | nil => simp [hb] at h
        | cons _ u => cases u <;> simp at h
    have hbeq : (b == dotByte) = false := beq_false_of_ne hb
    simp [segStateOf, hbeq, hne1, hne2]

private theorem pathDfaStep_false (s : UInt8) (bs : List UInt8) :
    (bs.foldl pathDfaStep (false, s)).1 = false := by
  induction bs generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, pathDfaStep]
    split
    · exact ih s
    · split
      · simpa using ih 0
      · split
        · split
          · exact ih 1
          · split
            · exact ih 2
            · exact ih 3
        · exact ih 3

private theorem pathDfa_aux_equiv (cur bs : List UInt8) (v : Bool)
    (hcur : v = true → ∀ b ∈ cur, b ≠ nulByte ∧ b ≠ slashByte) :
    let res := bs.foldl pathDfaStep (v, segStateOf cur.reverse)
    (res.1 && (res.2 == 3)) = (v && (splitOnSlashAux cur bs).all isSafeSegmentSpec) := by
  induction bs generalizing cur v with
  | nil =>
    simp only [List.foldl_nil, splitOnSlashAux, List.all_cons, List.all_nil, Bool.and_true]
    cases v with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      exact segStateOf_eq_3_iff cur.reverse fun b hb => hcur rfl b (List.mem_reverse.mp hb)
  | cons b rest ih =>
    simp only [List.foldl_cons, splitOnSlashAux]
    by_cases hnul : b = nulByte
    · subst hnul
      have hns : (nulByte == slashByte) = false := by decide
      simp only [pathDfaStep, beq_self_eq_true, ↓reduceIte, hns, Bool.false_eq_true]
      rw [pathDfaStep_false, Bool.false_and]
      have hbad : (splitOnSlashAux (nulByte :: cur) rest).all isSafeSegmentSpec = false := by
        have hmem : nulByte ∈ formatSegments (splitOnSlashAux (nulByte :: cur) rest) := by
          rw [formatSegments_splitOnSlashAux]
          simp
        rcases mem_formatSegments_mem hmem with heq | ⟨seg, hseg, hmnul⟩
        · exact absurd heq (by decide)
        · have hf : isSafeSegmentSpec seg = false :=
            Bool.eq_false_iff.mpr fun ht =>
              ((isSafeSegmentSpec_facts ht).2.1 nulByte hmnul).1 rfl
          exact Bool.eq_false_iff.mpr fun hall => by
            have := List.all_eq_true.mp hall seg hseg
            simp [hf] at this
      simp [hbad]
    · by_cases hslash : b = slashByte
      · subst hslash
        have hnn : (slashByte == nulByte) = false := by decide
        simp only [pathDfaStep, hnn, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          List.all_cons]
        have hst0 : (0 : UInt8) = segStateOf ([] : List UInt8).reverse := rfl
        rw [hst0]
        have hih := ih [] (v && (segStateOf cur.reverse == 3)) (fun _ _ hm => by cases hm)
        rw [hih]
        cases v with
        | false => simp
        | true =>
          simp only [Bool.true_and]
          rw [segStateOf_eq_3_iff cur.reverse fun x hx => hcur rfl x (List.mem_reverse.mp hx)]
      · have hnn : (b == nulByte) = false := beq_false_of_ne hnul
        have hns : (b == slashByte) = false := beq_false_of_ne hslash
        simp only [pathDfaStep, hnn, hns, Bool.false_eq_true, ↓reduceIte]
        have hrev : (b :: cur).reverse = cur.reverse ++ [b] := List.reverse_cons
        have hstep := segStateOf_append_byte cur.reverse b
        have heq : (if b == dotByte then
              if segStateOf cur.reverse == 0 then (v, (1 : UInt8))
              else if segStateOf cur.reverse == 1 then (v, 2)
              else (v, 3)
            else (v, 3)) = (v, segStateOf (b :: cur).reverse) := by
          rw [hrev, hstep]
          by_cases hd : b == dotByte
          · simp only [hd, ↓reduceIte]
            by_cases h0 : segStateOf cur.reverse == 0
            · simp [h0]
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : segStateOf cur.reverse == 1
              · simp [h1]
              · simp [h1]
          · simp [hd]
        rw [heq]
        exact ih (b :: cur) v fun hv x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hnul, hslash⟩
          · exact hcur hv x hx'

private theorem pathDfaRun_equiv {bs : List UInt8} (hne : bs ≠ []) :
    let res := pathDfaRun bs
    (res.1 && (res.2 == 3)) = isSafeRelPathSpec bs := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b rest =>
    have h := pathDfa_aux_equiv [] (b :: rest) true (fun _ _ hm => by cases hm)
    have hst : segStateOf ([] : List UInt8).reverse = 0 := rfl
    rw [hst, Bool.true_and] at h
    unfold pathDfaRun isSafeRelPathSpec parseRelPathSpec splitOnSlash
    dsimp only
    rw [h]
    cases (splitOnSlashAux [] (b :: rest)).all isSafeSegmentSpec <;> rfl

/-- Single-segment 4-state DFA step (rejects both NUL and `'/'`). -/
private def segDfaStep (st : Bool × UInt8) (b : UInt8) : Bool × UInt8 :=
  if b == nulByte then
    (false, st.2)
  else if b == slashByte then
    (false, st.2)
  else if b == dotByte then
    if st.2 == 0 then (st.1, 1)
    else if st.2 == 1 then (st.1, 2)
    else (st.1, 3)
  else
    (st.1, 3)

private def segDfaRun (bs : List UInt8) : Bool × UInt8 :=
  bs.foldl segDfaStep (true, 0)

private theorem segDfaStep_false (s : UInt8) (bs : List UInt8) :
    (bs.foldl segDfaStep (false, s)).1 = false := by
  induction bs generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.foldl_cons, segDfaStep]
    split
    · exact ih s
    · split
      · exact ih s
      · split
        · split
          · exact ih 1
          · split
            · exact ih 2
            · exact ih 3
        · exact ih 3

private theorem segDfa_aux_equiv (cur bs : List UInt8) (v : Bool)
    (hcur : v = true → ∀ b ∈ cur, b ≠ nulByte ∧ b ≠ slashByte) :
    let res := bs.foldl segDfaStep (v, segStateOf cur.reverse)
    (res.1 && (res.2 == 3)) = (v && isSafeSegmentSpec (cur.reverse ++ bs)) := by
  induction bs generalizing cur v with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    cases v with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      exact segStateOf_eq_3_iff cur.reverse fun b hb => hcur rfl b (List.mem_reverse.mp hb)
  | cons b rest ih =>
    simp only [List.foldl_cons]
    by_cases hnul : b = nulByte
    · subst hnul
      simp only [segDfaStep, beq_self_eq_true, ↓reduceIte]
      rw [segDfaStep_false, Bool.false_and]
      have hbad : isSafeSegmentSpec (cur.reverse ++ nulByte :: rest) = false :=
        Bool.eq_false_iff.mpr fun ht =>
          ((isSafeSegmentSpec_facts ht).2.1 nulByte (by simp)).1 rfl
      simp [hbad]
    · by_cases hslash : b = slashByte
      · subst hslash
        have hnn : (slashByte == nulByte) = false := by decide
        simp only [segDfaStep, hnn, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        rw [segDfaStep_false, Bool.false_and]
        have hbad : isSafeSegmentSpec (cur.reverse ++ slashByte :: rest) = false :=
          Bool.eq_false_iff.mpr fun ht =>
            ((isSafeSegmentSpec_facts ht).2.1 slashByte (by simp)).2 rfl
        simp [hbad]
      · have hnn : (b == nulByte) = false := beq_false_of_ne hnul
        have hns : (b == slashByte) = false := beq_false_of_ne hslash
        simp only [segDfaStep, hnn, hns, Bool.false_eq_true, ↓reduceIte]
        have hrev : (b :: cur).reverse = cur.reverse ++ [b] := List.reverse_cons
        have hstep := segStateOf_append_byte cur.reverse b
        have heq : (if b == dotByte then
              if segStateOf cur.reverse == 0 then (v, (1 : UInt8))
              else if segStateOf cur.reverse == 1 then (v, 2)
              else (v, 3)
            else (v, 3)) = (v, segStateOf (b :: cur).reverse) := by
          rw [hrev, hstep]
          by_cases hd : b == dotByte
          · simp only [hd, ↓reduceIte]
            by_cases h0 : segStateOf cur.reverse == 0
            · simp [h0]
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : segStateOf cur.reverse == 1
              · simp [h1]
              · simp [h1]
          · simp [hd]
        rw [heq]
        have happ : (b :: cur).reverse ++ rest = cur.reverse ++ b :: rest := by
          simp [List.reverse_cons, List.append_assoc]
        rw [← happ]
        exact ih (b :: cur) v fun hv x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hnul, hslash⟩
          · exact hcur hv x hx'

private theorem segDfaRun_equiv (bs : List UInt8) :
    let res := segDfaRun bs
    (res.1 && (res.2 == 3)) = isSafeSegmentSpec bs := by
  have h := segDfa_aux_equiv [] bs true (fun _ _ hm => by cases hm)
  have hst : segStateOf ([] : List UInt8).reverse = 0 := rfl
  rw [hst, Bool.true_and] at h
  simpa [segDfaRun] using h

private theorem segDfaRun_append_byte (bs : List UInt8) (b : UInt8) :
    segDfaRun (bs ++ [b]) = segDfaStep (segDfaRun bs) b := by
  simp [segDfaRun, List.foldl_append]

private theorem pathDfaRun_append_byte (bs : List UInt8) (b : UInt8) :
    pathDfaRun (bs ++ [b]) = pathDfaStep (pathDfaRun bs) b := by
  simp [pathDfaRun, List.foldl_append]

/-! ## Last-slash specification and relation to `parentRelPathSpec` and `basenameSpec` -/

/-- Return the index of the last `'/'` (`0x2F`) byte in `bs`, or `none` if `bs` contains no `'/'`. -/
@[expose] public def lastSlashIdx : List UInt8 → Option Nat
  | [] => none
  | b :: rest =>
    match lastSlashIdx rest with
    | some k => some (k + 1)
    | none => if b == slashByte then some 0 else none

private theorem lastSlashIdx_append_byte (bs : List UInt8) (b : UInt8) :
    lastSlashIdx (bs ++ [b]) =
      if b == slashByte then some bs.length else lastSlashIdx bs := by
  induction bs with
  | nil => simp [lastSlashIdx]
  | cons x xs ih =>
    simp only [List.cons_append, lastSlashIdx, ih]
    by_cases hb : b == slashByte
    · simp [hb, List.length_cons]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]

private theorem lastSlashIdx_lt {bs : List UInt8} {k : Nat} (h : lastSlashIdx bs = some k) :
    k < bs.length := by
  induction bs generalizing k with
  | nil => simp [lastSlashIdx] at h
  | cons x xs ih =>
    simp only [lastSlashIdx] at h
    cases hxs : lastSlashIdx xs with
    | some j =>
      simp only [hxs, Option.some.injEq] at h; subst h
      have := ih hxs; simp; omega
    | none =>
      simp only [hxs] at h
      split at h
      · injection h with h; subst h; simp
      · cases h

private theorem lastSlashIdx_none_iff (bs : List UInt8) :
    lastSlashIdx bs = none ↔ ∀ b ∈ bs, b ≠ slashByte := by
  induction bs with
  | nil => simp [lastSlashIdx]
  | cons x xs ih =>
    simp only [lastSlashIdx]
    cases hxs : lastSlashIdx xs with
    | some j =>
      constructor
      · intro h; cases h
      · intro hall
        have hnone : lastSlashIdx xs = none := ih.mpr fun b hb => hall b (List.mem_cons_of_mem _ hb)
        rw [hnone] at hxs; cases hxs
    | none =>
      have hxsNo := ih.mp hxs
      by_cases hbeq : x == slashByte
      · simp only [hbeq, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro hall
          exact absurd (beq_iff_eq.mp hbeq) (hall x (List.mem_cons_self ..))
      · have hx : x ≠ slashByte := fun h => hbeq (beq_iff_eq.mpr h)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, true_iff]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hx
        · exact hxsNo b hb'

private theorem lastSlashIdx_formatSegments_single (seg : List UInt8)
    (hno : ∀ b ∈ seg, b ≠ slashByte) :
    lastSlashIdx (formatSegments [seg]) = none :=
  (lastSlashIdx_none_iff seg).mpr hno

private theorem lastSlashIdx_append_slash_no (pre suf : List UInt8)
    (hno : ∀ b ∈ suf, b ≠ slashByte) :
    lastSlashIdx (pre ++ slashByte :: suf) = some pre.length := by
  induction pre with
  | nil =>
    have hsuf : lastSlashIdx suf = none := (lastSlashIdx_none_iff suf).mpr hno
    simp [lastSlashIdx, hsuf]
  | cons x xs ih =>
    simp only [List.cons_append, lastSlashIdx, ih, List.length_cons]

private theorem parent_basename_of_lastSlash {bs : List UInt8}
    (hsafe : isSafeRelPathSpec bs = true) (hne : bs ≠ []) :
    match lastSlashIdx bs with
    | none => parentRelPathSpec bs = some [] ∧ basenameSpec bs = some bs
    | some k =>
      k < bs.length ∧
        parentRelPathSpec bs = some (bs.take k) ∧
        basenameSpec bs = some (bs.drop (k + 1)) := by
  unfold isSafeRelPathSpec at hsafe
  cases hp : parseRelPathSpec bs with
  | none => simp [hp] at hsafe
  | some segs =>
    have hfmt := formatSegments_parseRelPathSpec hp
    have hval := parseRelPathSpec_valid hp
    cases segs with
    | nil =>
      simp only [formatSegments] at hfmt
      rw [← hfmt] at hne
      exact absurd rfl hne
    | cons s0 rest =>
      cases rest with
      | nil =>
        simp only [formatSegments] at hfmt
        have hno : ∀ b ∈ s0, b ≠ slashByte := fun b hb =>
          ((isSafeSegmentSpec_facts (hval s0 (List.mem_cons_self ..))).2.1 b hb).2
        have hl : lastSlashIdx bs = none := by rw [← hfmt]; exact (lastSlashIdx_none_iff s0).mpr hno
        simp [hl, parentRelPathSpec, basenameSpec, hp, formatSegments, hfmt]
      | cons s1 rest1 =>
        have hneSeg : s0 :: s1 :: rest1 ≠ [] := by simp
        let preSegs := (s0 :: s1 :: rest1).dropLast
        let lastSeg := (s0 :: s1 :: rest1).getLast hneSeg
        have hpreNe : preSegs ≠ [] := by simp [preSegs]
        have hsplit : preSegs ++ [lastSeg] = s0 :: s1 :: rest1 :=
          dropLast_append_getLast_eq hneSeg
        have hfmtSplit : bs = formatSegments preSegs ++ slashByte :: lastSeg := by
          rw [← hfmt, ← hsplit, formatSegments_append preSegs [lastSeg] hpreNe (by simp)]
          rfl
        have hlastValid : isSafeSegmentSpec lastSeg = true :=
          hval lastSeg (List.getLast_mem hneSeg)
        have hnoLast : ∀ b ∈ lastSeg, b ≠ slashByte := fun b hb =>
          ((isSafeSegmentSpec_facts hlastValid).2.1 b hb).2
        have hl : lastSlashIdx bs = some (formatSegments preSegs).length := by
          rw [hfmtSplit]; exact lastSlashIdx_append_slash_no _ _ hnoLast
        have htake : bs.take (formatSegments preSegs).length = formatSegments preSegs := by
          rw [hfmtSplit, List.take_left]
        have hdrop : bs.drop ((formatSegments preSegs).length + 1) = lastSeg := by
          rw [hfmtSplit, List.drop_append]
          have h1 : List.drop ((formatSegments preSegs).length + 1) (formatSegments preSegs) = [] :=
            List.drop_eq_nil_of_le (by omega)
          rw [h1, List.nil_append]
          simp
        have hlt : (formatSegments preSegs).length < bs.length := by
          rw [hfmtSplit]; simp
        have hgl : (s0 :: s1 :: rest1).getLast? = some lastSeg :=
          List.getLast?_eq_some_getLast hneSeg
        simp only [hl, parentRelPathSpec, basenameSpec, hp, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, htake, hdrop, hgl]
        exact ⟨hlt, rfl, trivial⟩

/-! ## Common slice helpers for `mp prove` -/

private theorem sizeMax_eq : sizeMax = 4294967295 := rfl

private theorem range_usize_length (n : usize) :
    (Range.toList (⟨0, n⟩ : Range usize)).length = n := by
  simp only [Range.toList, List.length_map, List.length_range', Scalar.toNat, id_eq]
  omega

private theorem slice_toVector_toList {α : Type} (s : Slice α) :
    s.toVector.toList = s.toList := by
  simp [Slice.toVector]

private theorem slice_reborrow_eq {s x : Slice UInt8}
    (h : if 0 = 0 ∧ s.toList.length = s.toList.length then x.toList = s.toVector.toList
         else x.toList = (s.toVector.toList.drop 0).take s.toList.length) :
    x.toList = s.toList := by
  simp only [and_self, ↓reduceIte, slice_toVector_toList] at h; exact h

/-! ## Verified executable `mp def` implementations -/

-- Check whether `seg` is a valid single path segment (non-empty, no NUL or `'/'`, neither `"."`
-- nor `".."`).
public mp def isSafeSegment (seg : &[UInt8])
    ensures result = isSafeSegmentSpec seg.toList : Bool := do
  let mut valid := true
  let mut state : UInt8 := 0
  for b in seg
      invariant pref _ =>
        valid' = (segDfaRun (seg.toList.take pref.length)).1 ∧
        state' = (segDfaRun (seg.toList.take pref.length)).2 do
    if b == nulByte then
      valid := false
    else if b == slashByte then
      valid := false
    else if b == dotByte then
      if state == 0 then
        state := 1
      else if state == 1 then
        state := 2
      else
        state := 3
    else
      state := 3
  if valid then
    return state == 3
  else
    return false

mp prove isSafeSegment by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.b => simp [segDfaRun]
  case loop_exit.b.then =>
    unfold isSafeSegment.Post
    rw [range_usize_length, List.take_length] at hinv
    have heq := segDfaRun_equiv seg.toList
    rcases hinv with ⟨hv, hs⟩
    have hv' : (segDfaRun seg.toList).1 = true := by rw [← hv]; exact h_then
    rw [hs, ← heq, hv', Bool.true_and]
  case loop_exit.b.else =>
    unfold isSafeSegment.Post
    rw [range_usize_length, List.take_length] at hinv
    have heq := segDfaRun_equiv seg.toList
    rcases hinv with ⟨hv, _⟩
    have hv' : (segDfaRun seg.toList).1 = false := by
      rw [← hv]; exact Bool.eq_false_iff.mpr h_else
    rw [← heq, hv', Bool.false_and]
  all_goals
    first
    | ( have hlt : pref.length < seg.toList.length := by have := hsp.2; omega
        have hbi : seg.toVector[b]'(by omega) = seg.toList[pref.length]'(by omega) := by
          simp [Slice.toVector, hsp.1]
        rcases hinv with ⟨hv, hs⟩
        simp only [List.length_append, List.length_singleton, List.take_add_one,
          List.getElem?_eq_getElem hlt, Option.toList_some, segDfaRun_append_byte, segDfaStep,
          nulByte, slashByte, dotByte]
        simp only [Nat.zero_add, hbi, beq_iff_eq] at *
        rw [← hv, ← hs]
        simp_all
        done)
    | ( have := seg.bounded
        simp only [Scalar.toNat, id_eq, sizeMax_eq] at *
        first | contradiction | (exfalso; simp_all; omega) | omega)

-- Check whether `p` is a normalized safe relative POSIX path.
public mp def isSafeRelPath (p : &[UInt8])
    ensures result = isSafeRelPathSpec p.toList : Bool := do
  if p.len == 0 then
    return true
  let mut valid := true
  let mut state : UInt8 := 0
  for b in p
      invariant pref _ =>
        valid' = (pathDfaRun (p.toList.take pref.length)).1 ∧
        state' = (pathDfaRun (p.toList.take pref.length)).2 do
    if b == nulByte then
      valid := false
    else if b == slashByte then
      if state != 3 then
        valid := false
      state := 0
    else if b == dotByte then
      if state == 0 then
        state := 1
      else if state == 1 then
        state := 2
      else
        state := 3
    else
      state := 3
  if valid then
    return state == 3
  else
    return false

mp prove isSafeRelPath by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case post.then =>
    unfold isSafeRelPath.Post isSafeRelPathSpec
    have h0 : p.toList.length = 0 := by simpa [Slice.len, beq_iff_eq] using h_then
    have hnil : p.toList = [] := List.eq_nil_of_length_eq_zero h0
    simp [hnil, parseRelPathSpec]
  case loop_entry.b.else => simp [pathDfaRun]
  case loop_exit.b.else.then =>
    unfold isSafeRelPath.Post
    rw [range_usize_length, List.take_length] at hinv
    have hne : p.toList ≠ [] := by intro he; simp [he] at h_else
    have heq := pathDfaRun_equiv hne
    rcases hinv with ⟨hv, hs⟩
    have hv' : (pathDfaRun p.toList).1 = true := by rw [← hv]; exact h_then
    rw [hs, ← heq, hv', Bool.true_and]
  case loop_exit.b.else.else =>
    unfold isSafeRelPath.Post
    rw [range_usize_length, List.take_length] at hinv
    have hne : p.toList ≠ [] := by intro he; simp [he] at h_else
    have heq := pathDfaRun_equiv hne
    rcases hinv with ⟨hv, _⟩
    have hv' : (pathDfaRun p.toList).1 = false := by
      rw [← hv]; exact Bool.eq_false_iff.mpr h_else_2
    rw [← heq, hv', Bool.false_and]
  all_goals
    first
    | ( have hlt : pref.length < p.toList.length := by have := hsp.2; omega
        have hbi : p.toVector[b]'(by omega) = p.toList[pref.length]'(by omega) := by
          simp [Slice.toVector, hsp.1]
        rcases hinv with ⟨hv, hs⟩
        simp only [List.length_append, List.length_singleton, List.take_add_one,
          List.getElem?_eq_getElem hlt, Option.toList_some, pathDfaRun_append_byte, pathDfaStep,
          nulByte, slashByte, dotByte]
        simp only [Nat.zero_add, hbi, beq_iff_eq, bne_iff_ne, ne_eq] at *
        rw [← hv, ← hs]
        simp_all
        done)
    | ( have := p.bounded
        simp only [Scalar.toNat, id_eq, sizeMax_eq] at *
        first | contradiction | (exfalso; simp_all; omega) | omega)

-- Find the index of the last `'/'` byte in `p`, or return `err ()` if `p` contains no `'/'`.
private mp def findLastSlash (p : &[UInt8])
    ensures (∀ k, result = ok k → lastSlashIdx p.toList = some k ∧ k < p.len) ∧
      (result = err () → lastSlashIdx p.toList = none) : Result Unit usize := do
  let mut found := false
  let mut pos : usize := 0
  let mut idx : usize := 0
  for b in p
      invariant pref _ =>
        idx' = pref.length ∧
        (found' = true → lastSlashIdx (p.toList.take pref.length) = some pos') ∧
        (found' = false → lastSlashIdx (p.toList.take pref.length) = none) do
    if b == slashByte then
      found := true
      pos := idx
    idx := idx + 1
  if found then
    return ok pos
  else
    return err ()

mp prove findLastSlash by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.b =>
    refine ⟨rfl, (fun h => by cases h), fun _ => rfl⟩
  case loop_step.b.then =>
    have hlt : pref.length < p.toList.length := by have := hsp.2; omega
    have hbi : p.toVector[b]'(by omega) = p.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hbeq : p.toList[pref.length]'(by omega) == slashByte := by
      simpa [Nat.zero_add, hbi] using h_then
    rcases hinv with ⟨hidx, _, _⟩
    refine ⟨by simp [hidx], fun _ => ?_, (fun h => by cases h)⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt, Option.toList_some, lastSlashIdx_append_byte, hbeq, ↓reduceIte,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt), hidx]
  case loop_step.b.else =>
    have hlt : pref.length < p.toList.length := by have := hsp.2; omega
    have hbi : p.toVector[b]'(by omega) = p.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    have hne : (p.toList[pref.length]'(by omega) == slashByte) = false := by
      apply Bool.eq_false_iff.mpr
      simpa [Nat.zero_add, hbi] using h_else
    rcases hinv with ⟨hidx, ht, hf⟩
    refine ⟨by simp [hidx], fun hv => ?_, fun hv => ?_⟩
    · simp only [List.length_append, List.length_singleton, List.take_add_one,
        List.getElem?_eq_getElem hlt, Option.toList_some, lastSlashIdx_append_byte, hne,
        Bool.false_eq_true, ↓reduceIte]
      exact ht hv
    · simp only [List.length_append, List.length_singleton, List.take_add_one,
        List.getElem?_eq_getElem hlt, Option.toList_some, lastSlashIdx_append_byte, hne,
        Bool.false_eq_true, ↓reduceIte]
      exact hf hv
  case loop_exit.b.then =>
    unfold findLastSlash.Post
    rw [range_usize_length, List.take_length] at hinv
    have hls := hinv.2.1 h_then
    constructor
    · intro k hk
      injection hk with hk; subst hk
      exact ⟨hls, by simpa [Slice.len] using lastSlashIdx_lt hls⟩
    · intro h; cases h
  case loop_exit.b.else =>
    unfold findLastSlash.Post
    rw [range_usize_length, List.take_length] at hinv
    have hls := hinv.2.2 (Bool.eq_false_iff.mpr h_else)
    constructor
    · intro _ h; cases h
    · intro _; exact hls
  all_goals
    have := p.bounded
    try have _hidx := hinv.1
    try have _hlt : pref.length < p.toList.length := by have := hsp.2; omega
    try dsimp at *
    simp only [Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | omega

-- Compute the basename byte span within a non-empty safe relative path `p`.
public mp def basenameSpan (p : &[UInt8])
    ensures
      (∀ sp, result = ok sp →
        sp.start + sp.len ≤ p.len ∧
          basenameSpec p.toList = some ((p.toList.drop sp.start).take sp.len)) ∧
      (result = err () → basenameSpec p.toList = none) : Result Unit PathSpan := do
  if p.len == 0 then
    return err ()
  if !isSafeRelPath p then
    return err ()
  match findLastSlash p with
  | ok k =>
    let start := k + 1
    return ok ⟨start, p.len - start⟩
  | err _ =>
    return ok ⟨0, p.len⟩

private theorem eq_false_of_bang {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

private theorem eq_true_of_not_bang {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

private theorem isSafeRelPath_of_reborrow {p x : Slice UInt8} {r : Bool}
    (hx : if 0 = 0 ∧ p.toList.length = p.toList.length then x.toList = p.toVector.toList
          else x.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hp : isSafeRelPath.Post x r) : r = isSafeRelPathSpec p.toList := by
  rw [← slice_reborrow_eq hx]; exact hp

private theorem findLastSlash_of_reborrow {p x : Slice UInt8} {res : Result Unit usize}
    (hx : if 0 = 0 ∧ p.toList.length = p.toList.length then x.toList = p.toVector.toList
          else x.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hp : findLastSlash.Post x res) :
    (∀ k, res = ok k → lastSlashIdx p.toList = some k ∧ k < p.toList.length) ∧
      (res = err () → lastSlashIdx p.toList = none) := by
  have heq := slice_reborrow_eq hx
  simpa [findLastSlash.Post, heq, Slice.len] using hp

mp prove basenameSpan by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    unfold basenameSpan.Post
    have h0 : p.toList.length = 0 := by simpa [Slice.len, beq_iff_eq] using h_then
    have hnil : p.toList = [] := List.eq_nil_of_length_eq_zero h0
    exact ⟨(fun _ h => by cases h), fun _ => by simp [hnil, basenameSpec, parseRelPathSpec]⟩
  case post.else.then =>
    unfold basenameSpan.Post
    have hsafe := isSafeRelPath_of_reborrow (by assumption) h_isSafeRelPath
    have hbad : isSafeRelPathSpec p.toList = false := by
      rw [← hsafe]; exact eq_false_of_bang h_then
    have hnone : parseRelPathSpec p.toList = none := by
      cases hpr : parseRelPathSpec p.toList with
      | none => rfl
      | some _ => simp [isSafeRelPathSpec, hpr] at hbad
    exact ⟨(fun _ h => by cases h), fun _ => by simp [basenameSpec, hnone]⟩
  case post.else.else.findLastSlash_ok =>
    unfold basenameSpan.Post
    have hsafeEq := isSafeRelPath_of_reborrow (by assumption) h_isSafeRelPath
    have hsafe : isSafeRelPathSpec p.toList = true := by
      rw [← hsafeEq]; exact eq_true_of_not_bang h_else_2
    have hne : p.toList ≠ [] := by intro he; simp [he] at h_else
    have hfl := findLastSlash_of_reborrow (by assumption) h_findLastSlash
    obtain ⟨hls, hklt⟩ := hfl.1 _ (by assumption)
    have hpb := parent_basename_of_lastSlash hsafe hne
    rw [hls] at hpb
    constructor
    · intro sp hsp
      injection hsp with hsp; subst hsp
      refine ⟨by simp only [Slice.len]; omega, ?_⟩
      rw [hpb.2.2, List.take_of_length_le (by simp)]
    · intro h; cases h
  case post.else.else.findLastSlash_err =>
    unfold basenameSpan.Post
    have hsafeEq := isSafeRelPath_of_reborrow (by assumption) h_isSafeRelPath
    have hsafe : isSafeRelPathSpec p.toList = true := by
      rw [← hsafeEq]; exact eq_true_of_not_bang h_else_2
    have hne : p.toList ≠ [] := by intro he; simp [he] at h_else
    have hfl := findLastSlash_of_reborrow (by assumption) h_findLastSlash
    have hls := hfl.2 (by assumption)
    have hpb := parent_basename_of_lastSlash hsafe hne
    rw [hls] at hpb
    constructor
    · intro sp hsp
      injection hsp with hsp; subst hsp
      exact ⟨by simp [Slice.len], by simpa [Slice.len] using hpb.2⟩
    · intro h; cases h
  all_goals
    try have := p.bounded
    try (have hfl := findLastSlash_of_reborrow (by assumption) h_findLastSlash
         obtain ⟨_, _⟩ := hfl.1 _ (by assumption))
    mp_split_hyps
    try simp only [Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | omega | (focus (repeat' apply And.intro); all_goals omega)

-- Compute the parent directory byte span within a non-empty safe relative path `p`.
public mp def parentSpan (p : &[UInt8])
    ensures
      (∀ sp, result = ok sp →
        sp.start + sp.len ≤ p.len ∧
          parentRelPathSpec p.toList = some ((p.toList.drop sp.start).take sp.len)) ∧
      (result = err () → parentRelPathSpec p.toList = none) : Result Unit PathSpan := do
  if p.len == 0 then
    return err ()
  if !isSafeRelPath p then
    return err ()
  match findLastSlash p with
  | ok k =>
    return ok ⟨0, k⟩
  | err _ =>
    return ok ⟨0, 0⟩

mp prove parentSpan by
  mp_vcgen
  all_goals try exact trivial
  case post.then =>
    unfold parentSpan.Post
    have h0 : p.toList.length = 0 := by simpa [Slice.len, beq_iff_eq] using h_then
    have hnil : p.toList = [] := List.eq_nil_of_length_eq_zero h0
    exact ⟨(fun _ h => by cases h), fun _ => by simp [hnil, parentRelPathSpec, parseRelPathSpec]⟩
  case post.else.then =>
    unfold parentSpan.Post
    have hsafe := isSafeRelPath_of_reborrow (by assumption) h_isSafeRelPath
    have hbad : isSafeRelPathSpec p.toList = false := by
      rw [← hsafe]; exact eq_false_of_bang h_then
    have hnone : parseRelPathSpec p.toList = none := by
      cases hpr : parseRelPathSpec p.toList with
      | none => rfl
      | some _ => simp [isSafeRelPathSpec, hpr] at hbad
    exact ⟨(fun _ h => by cases h), fun _ => by simp [parentRelPathSpec, hnone]⟩
  case post.else.else.findLastSlash_ok =>
    unfold parentSpan.Post
    have hsafeEq := isSafeRelPath_of_reborrow (by assumption) h_isSafeRelPath
    have hsafe : isSafeRelPathSpec p.toList = true := by
      rw [← hsafeEq]; exact eq_true_of_not_bang h_else_2
    have hne : p.toList ≠ [] := by intro he; simp [he] at h_else
    have hfl := findLastSlash_of_reborrow (by assumption) h_findLastSlash
    obtain ⟨hls, hklt⟩ := hfl.1 _ (by assumption)
    have hpb := parent_basename_of_lastSlash hsafe hne
    rw [hls] at hpb
    constructor
    · intro sp hsp
      injection hsp with hsp; subst hsp
      exact ⟨by simp only [Slice.len]; omega, by simpa using hpb.2.1⟩
    · intro h; cases h
  case post.else.else.findLastSlash_err =>
    unfold parentSpan.Post
    have hsafeEq := isSafeRelPath_of_reborrow (by assumption) h_isSafeRelPath
    have hsafe : isSafeRelPathSpec p.toList = true := by
      rw [← hsafeEq]; exact eq_true_of_not_bang h_else_2
    have hne : p.toList ≠ [] := by intro he; simp [he] at h_else
    have hfl := findLastSlash_of_reborrow (by assumption) h_findLastSlash
    have hls := hfl.2 (by assumption)
    have hpb := parent_basename_of_lastSlash hsafe hne
    rw [hls] at hpb
    constructor
    · intro sp hsp
      injection hsp with hsp; subst hsp
      exact ⟨by simp, by simpa using hpb.1⟩
    · intro h; cases h
  all_goals
    try have := p.bounded
    mp_split_hyps
    try simp only [sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | omega | (focus (repeat' apply And.intro); all_goals omega)

/-- Writing byte `b` at index `k` preserves the first `k` bytes and appends `b` to `take (k + 1)`. -/
private theorem take_set_append {n : Nat} (v : Vector UInt8 n) (k : Nat) (b : UInt8) (hk : k < n) :
    (v.set k b hk).toList.take (k + 1) = v.toList.take k ++ [b] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.succ_le_of_lt hk), Nat.min_eq_left (Nat.le_of_lt hk)]
  · intro i hi _
    simp only [List.length_take, Vector.length_toList, Nat.min_eq_left (Nat.succ_le_of_lt hk)] at hi
    by_cases hlt : i < k
    · simp only [List.getElem_take, Vector.toList_set, List.getElem_set_ne (show k ≠ i by omega),
        List.getElem_append_left (show i < (v.toList.take k).length by simp; omega)]
    · have heq : i = k := by omega
      subst heq
      simp only [List.getElem_take, Vector.toList_set, List.getElem_set_self,
        List.getElem_append_right (show (v.toList.take i).length ≤ i by simp [Nat.min_le_left])]
      simp [Nat.min_eq_left (Nat.le_of_lt hk)]

-- Copy `src` into `dst` starting at byte offset `off`, preserving the prefix `dst[0..<off]`.
private mp def copySliceAt (src : &[UInt8]) (dst : &mut [UInt8]) (off : usize)
    requires off + src.len ≤ dst.len
    ensures dst'.toList.take (off + src.len) = dst.toList.take off ++ src.toList : Unit := do
  let mut idx : usize := 0
  for b in src
      invariant pref _ =>
        idx' = pref.length ∧
        dst'.toList.take (off + pref.length) =
          dst.toList.take off ++ src.toList.take pref.length do
    dst[off + idx] := b
    idx := idx + 1

mp prove copySliceAt by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.b =>
    refine ⟨rfl, by simp⟩
  case loop_step.b =>
    have hlt : pref.length < src.toList.length := by have := hsp.2; omega
    have hbi : src.toVector[b]'(by omega) = src.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    rcases hinv with ⟨hidx, htake⟩
    refine ⟨by simp [hidx], ?_⟩
    have _hpre : off + src.toList.length ≤ dst.toList.length := by
      have hp := h_pre; simp only [copySliceAt.Pre, Slice.len] at hp; exact hp.1
    have hlen' : dst'.toList.length = dst.toList.length := by simp
    have hstep := take_set_append dst' (off + pref.length)
      (src.toVector[b]'(by omega)) (by omega)
    simp only [List.length_append, List.length_singleton, Nat.zero_add]
    have hset : ((dst'.set (off + idx') (src.toVector[b]'(by omega))
        (by omega)).toList.take (off + (pref.length + 1))) =
        dst'.toList.take (off + pref.length) ++ [src.toList[pref.length]'(by omega)] := by
      rw [show off + (pref.length + 1) = off + pref.length + 1 by omega]
      simpa [hidx, hbi] using hstep
    rw [hset, htake, List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
      List.append_assoc]
  case loop_exit.b =>
    unfold copySliceAt.Post
    rw [range_usize_length, List.take_length] at hinv
    exact hinv.2
  all_goals
    have := src.bounded
    have := dst.bounded
    try have _hidx := hinv.1
    try have _hlt : pref.length < src.toList.length := by have := hsp.2; omega
    try dsimp at *
    simp only [copySliceAt.Pre, Slice.len, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | omega

-- Join two safe relative paths `lhs` and `rhs` into the front of `dst`, returning the number of
-- bytes written, or `err ()` (leaving `dst` unchanged) if either path is unsafe or `dst` is too
-- small.
public mp def joinRelPath (lhs rhs : &[UInt8]) (dst : &mut [UInt8])
    ensures
      (∀ n, result = ok n →
        ∃ out, joinRelPathSpec lhs.toList rhs.toList = some out ∧ n = out.length ∧ n ≤ dst.len ∧
          dst'.toList.take n = out) ∧
      (result = err () →
        (joinRelPathSpec lhs.toList rhs.toList = none ∨
          ∃ out, joinRelPathSpec lhs.toList rhs.toList = some out ∧ dst.len < out.length) ∧
        dst'.toList = dst.toList) :
    Result Unit usize := do
  if !isSafeRelPath lhs then
    return err ()
  if !isSafeRelPath rhs then
    return err ()
  if lhs.len == 0 then
    if dst.len < rhs.len then
      return err ()
    copySliceAt rhs (&mut dst) 0
    return ok rhs.len
  else if rhs.len == 0 then
    if dst.len < lhs.len then
      return err ()
    copySliceAt lhs (&mut dst) 0
    return ok lhs.len
  else
    if dst.len < lhs.len then
      return err ()
    if dst.len - lhs.len < 1 then
      return err ()
    if dst.len - lhs.len - 1 < rhs.len then
      return err ()
    copySliceAt lhs (&mut dst) 0
    dst[lhs.len] := slashByte
    copySliceAt rhs (&mut dst) (lhs.len + 1)
    return ok (lhs.len + 1 + rhs.len)

private theorem joinRelPath_err_unsafe {a b : List UInt8}
    (h : isSafeRelPathSpec a = false ∨ isSafeRelPathSpec b = false) :
    joinRelPathSpec a b = none := by
  rw [joinRelPathSpec_eq]
  rcases h with h | h <;> simp [h]

private theorem copySliceAt_of_reborrow {src x dst : Slice UInt8}
    {dst' : Vector UInt8 dst.toList.length} {off : usize}
    (hx : if 0 = 0 ∧ src.toList.length = src.toList.length then x.toList = src.toVector.toList
          else x.toList = (src.toVector.toList.drop 0).take src.toList.length)
    (hp : copySliceAt.Post x dst off () dst') :
    dst'.toList.take (off + src.toList.length) = dst.toList.take off ++ src.toList := by
  have heq := slice_reborrow_eq hx
  simpa [copySliceAt.Post, heq, Slice.len] using hp

private theorem joinRelPath_err_short {a b dst : Slice UInt8} (out : List UInt8)
    (hj : joinRelPathSpec a.toList b.toList = some out) (hshort : dst.toList.length < out.length) :
    joinRelPath.Post a b dst (err ()) dst.toVector := by
  unfold joinRelPath.Post
  exact ⟨(fun _ h => by cases h), fun _ => ⟨Or.inr ⟨out, hj, hshort⟩, slice_toVector_toList dst⟩⟩

private theorem joinRelPath_err_none {a b dst : Slice UInt8}
    (hnone : joinRelPathSpec a.toList b.toList = none) :
    joinRelPath.Post a b dst (err ()) dst.toVector := by
  unfold joinRelPath.Post
  exact ⟨(fun _ h => by cases h), fun _ => ⟨Or.inl hnone, slice_toVector_toList dst⟩⟩

private theorem joinRelPath_ok_branch {a b dst : Slice UInt8}
    {dst' : Vector UInt8 dst.toList.length} (out : List UInt8) {k : usize}
    (hj : joinRelPathSpec a.toList b.toList = some out) (hlen : k = out.length)
    (hfit : k ≤ dst.toList.length) (htake : dst'.toList.take k = out) :
    joinRelPath.Post a b dst (ok k) dst' := by
  unfold joinRelPath.Post
  exact ⟨(fun n hn => by injection hn with hn; subst hn; exact ⟨out, hj, hlen, hfit, htake⟩),
    fun h => by cases h⟩

private theorem isSafe_true_of_reborrow {p x : Slice UInt8} {r : Bool}
    (hx : if 0 = 0 ∧ p.toList.length = p.toList.length then x.toList = p.toVector.toList
          else x.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hp : isSafeRelPath.Post x r) (hnot : ¬(!r) = true) : isSafeRelPathSpec p.toList = true := by
  rw [← isSafeRelPath_of_reborrow hx hp]; exact eq_true_of_not_bang hnot

private theorem isSafe_false_of_reborrow {p x : Slice UInt8} {r : Bool}
    (hx : if 0 = 0 ∧ p.toList.length = p.toList.length then x.toList = p.toVector.toList
          else x.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hp : isSafeRelPath.Post x r) (hb : (!r) = true) : isSafeRelPathSpec p.toList = false := by
  rw [← isSafeRelPath_of_reborrow hx hp]; exact eq_false_of_bang hb

private theorem copySliceAt_pre_of_reborrow {src x dst xd : Slice UInt8} {off : usize}
    (hs : if 0 = 0 ∧ src.toList.length = src.toList.length then x.toList = src.toVector.toList
          else x.toList = (src.toVector.toList.drop 0).take src.toList.length)
    (hd : if 0 + 0 = 0 ∧ dst.toList.length - 0 = dst.toList.length then xd.toList = dst.toVector.toList
          else xd.toList = (dst.toVector.toList.drop (0 + 0)).take (dst.toList.length - 0))
    (hle : off + src.toList.length ≤ dst.toList.length) :
    copySliceAt.Pre x xd off := by
  have es := slice_reborrow_eq hs
  have ed : xd.toList = dst.toList := by
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at hd; exact hd
  have hbd := dst.bounded
  simp only [copySliceAt.Pre, es, ed, Slice.len, sizeMax_eq] at *
  exact ⟨hle, by omega⟩

private theorem copySliceAt_pre_of_vec_reborrow {src x dst : Slice UInt8}
    {v : Vector UInt8 dst.toList.length} {xd : Slice UInt8} {off : usize}
    (hs : if 0 = 0 ∧ src.toList.length = src.toList.length then x.toList = src.toVector.toList
          else x.toList = (src.toVector.toList.drop 0).take src.toList.length)
    (hd : if 0 + 0 = 0 ∧ dst.toList.length - 0 = dst.toList.length then xd.toList = v.toList
          else xd.toList = (v.toList.drop (0 + 0)).take (dst.toList.length - 0))
    (hle : off + src.toList.length ≤ dst.toList.length) :
    copySliceAt.Pre x xd off := by
  have es := slice_reborrow_eq hs
  have ed : xd.toList = v.toList := by
    simp only [Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte] at hd; exact hd
  have hbd := dst.bounded
  simp only [copySliceAt.Pre, es, ed, Slice.len, Vector.length_toList, sizeMax_eq] at *
  exact ⟨hle, by omega⟩

mp prove joinRelPath by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, lhs.bounded⟩
  all_goals try exact ⟨by omega, rhs.bounded⟩
  all_goals try exact ⟨by omega, dst.bounded⟩
  all_goals
    try (
      show _ ≤ dst.toList.length ∧ _
      simp only [Slice.toList_ofVector, Vector.length_toList, Slice.len, Nat.zero_add, Nat.sub_zero,
        and_self, ↓reduceIte, slice_toVector_toList] at *
      exact ⟨Nat.le_refl _, by simp_all⟩)
  all_goals
    try (
      fail_if_success unfold joinRelPath.Post
      have _hd := dst.bounded
      have _hbu : Scalar.bound usize = 4294967296 := by rw [Scalar.bound_usize, sizeMax_eq]
      try simp only [sizeMax_eq] at _hd
      first
        | exact copySliceAt_pre_of_reborrow (by assumption) (by assumption)
            (by simp only [decide_eq_true_eq] at *; omega)
        | exact copySliceAt_pre_of_vec_reborrow (by assumption) (by assumption)
            (by simp only [decide_eq_true_eq] at h_else_5 h_else_6 h_else_7; omega)
        | (try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq, decide_eq_true_eq,
            Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte, slice_toVector_toList] at *
           first | omega | (exfalso; omega))
        | (exfalso; grind [Slice.bounded, Scalar.toNat_usize, _hbu, sizeMax_eq, Slice.len,
            slice_toVector_toList, Slice.toList_ofVector, Vector.length_toList, decide_eq_true_eq]))
  case post.then =>
    exact joinRelPath_err_none (joinRelPath_err_unsafe (Or.inl (isSafe_false_of_reborrow (by assumption) h_isSafeRelPath h_then)))
  case post.else.then =>
    exact joinRelPath_err_none (joinRelPath_err_unsafe (Or.inr (isSafe_false_of_reborrow (by assumption) h_isSafeRelPath_2 h_then)))
  case post.else.else.then.then =>
    have hsa := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath h_else
    have hsb := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath_2 h_else_2
    have ha0 : lhs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [beq_iff_eq] using h_then)
    exact joinRelPath_err_short rhs.toList (by rw [joinRelPathSpec_eq, hsa, hsb, ha0]; simp) (of_decide_eq_true h_then_2)
  case post.else.else.then.else =>
    have hsa := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath h_else
    have hsb := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath_2 h_else_2
    have ha0 : lhs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [beq_iff_eq] using h_then)
    have hge : ¬ (dst.toList.length < rhs.toList.length) := fun h => h_else_3 (decide_eq_true h)
    refine joinRelPath_ok_branch (a := lhs) (b := rhs) (dst := dst) (k := rhs.toList.length) rhs.toList
      (by rw [joinRelPathSpec_eq, hsa, hsb, ha0]; simp) rfl (by omega) ?_
    simp only [copySliceAt.Post, Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte,
      slice_toVector_toList, Slice.toList_ofVector, Slice.len, List.take_zero, List.nil_append] at *
    simp_all
  case post.else.else.else.then.then =>
    have hsa := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath h_else
    have hsb := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath_2 h_else_2
    have haNe : lhs.toList.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at h_else_3
    have hb0 : rhs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [beq_iff_eq] using h_then)
    exact joinRelPath_err_short lhs.toList (by rw [joinRelPathSpec_eq, hsa, hsb, haNe, hb0]; simp) (of_decide_eq_true h_then_2)
  case post.else.else.else.then.else =>
    have hsa := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath h_else
    have hsb := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath_2 h_else_2
    have haNe : lhs.toList.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at h_else_3
    have hb0 : rhs.toList = [] := List.eq_nil_of_length_eq_zero (by simpa [beq_iff_eq] using h_then)
    have hge : ¬ (dst.toList.length < lhs.toList.length) := fun h => h_else_4 (decide_eq_true h)
    refine joinRelPath_ok_branch (a := lhs) (b := rhs) (dst := dst) (k := lhs.toList.length) lhs.toList
      (by rw [joinRelPathSpec_eq, hsa, hsb, haNe, hb0]; simp) rfl (by omega) ?_
    simp only [copySliceAt.Post, Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte,
      slice_toVector_toList, Slice.toList_ofVector, Slice.len, List.take_zero, List.nil_append] at *
    simp_all
  case post.else.else.else.else.then | post.else.else.else.else.else.then | post.else.else.else.else.else.else.then =>
    have hsa := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath h_else
    have hsb := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath_2 h_else_2
    have haNe : lhs.toList.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at h_else_3
    have hbNe : rhs.toList.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at h_else_4
    refine joinRelPath_err_short (lhs.toList ++ slashByte :: rhs.toList)
      (by rw [joinRelPathSpec_eq, hsa, hsb, haNe, hbNe]; simp) ?_
    simp only [List.length_append, List.length_cons, decide_eq_true_eq] at *; omega
  case post.else.else.else.else.else.else.else =>
    have hsa := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath h_else
    have hsb := isSafe_true_of_reborrow (by assumption) h_isSafeRelPath_2 h_else_2
    have haNe : lhs.toList.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at h_else_3
    have hbNe : rhs.toList.isEmpty = false := List.isEmpty_eq_false_iff.mpr fun h => by simp [h] at h_else_4
    have hge1 : ¬ (dst.toList.length < lhs.toList.length) := fun h => h_else_5 (decide_eq_true h)
    have hge2 : ¬ (dst.toList.length - lhs.toList.length < 1) := fun h => h_else_6 (decide_eq_true h)
    have hge3 : ¬ (dst.toList.length - lhs.toList.length - 1 < rhs.toList.length) := fun h => h_else_7 (decide_eq_true h)
    refine joinRelPath_ok_branch (a := lhs) (b := rhs) (dst := dst)
      (k := lhs.toList.length + 1 + rhs.toList.length) (lhs.toList ++ slashByte :: rhs.toList)
      (by rw [joinRelPathSpec_eq, hsa, hsb, haNe, hbNe]; simp) (by simp; omega) (by omega) ?_
    simp only [copySliceAt.Post, Nat.zero_add, Nat.sub_zero, and_self, ↓reduceIte,
      slice_toVector_toList, Slice.toList_ofVector, Slice.len, List.take_zero, List.nil_append] at *
    have hset := congrArg (List.take (lhs.toList.length + 1)) ‹x.toList = _›
    rw [hset, take_set_append _ _ _ (by omega)] at h_copySliceAt_2
    simp_all [slashByte, List.append_assoc]

-- Check whether `ext` is a valid non-empty file extension (no NUL, `'/'`, or `'.'`).
private mp def isValidExt (ext : &[UInt8])
    ensures result = isValidExtSpec ext.toList : Bool := do
  if ext.len == 0 then
    return false
  let mut ok := true
  for b in ext
      invariant pref _ =>
        ok' = (ext.toList.take pref.length).all
          (fun x => x != nulByte && x != slashByte && x != dotByte) do
    if b == nulByte then
      ok := false
    else if b == slashByte then
      ok := false
    else if b == dotByte then
      ok := false
  return ok

mp prove isValidExt by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case post.then =>
    unfold isValidExt.Post isValidExtSpec
    have h0 : ext.toList.length = 0 := by simpa [Slice.len, beq_iff_eq] using h_then
    have hnil : ext.toList = [] := List.eq_nil_of_length_eq_zero h0
    simp [hnil]
  case loop_entry.b.else => simp
  case loop_exit.b.else =>
    unfold isValidExt.Post isValidExtSpec
    rw [range_usize_length, List.take_length] at hinv
    have hne : ext.toList ≠ [] := by intro he; simp [he] at h_else
    simp [hinv, List.isEmpty_eq_false_iff.mpr hne]
  all_goals
    first
    | ( have hlt : pref.length < ext.toList.length := by have := hsp.2; omega
        have hbi : ext.toVector[b]'(by omega) = ext.toList[pref.length]'(by omega) := by
          simp [Slice.toVector, hsp.1]
        simp only [List.length_append, List.length_singleton, List.take_add_one,
          List.getElem?_eq_getElem hlt, Option.toList_some, List.all_append, List.all_cons,
          List.all_nil, Bool.and_true]
        simp only [Nat.zero_add, hbi, beq_iff_eq] at *
        simp_all [bne_iff_ne]
        done)
    | ( have := ext.bounded
        simp only [Scalar.toNat, id_eq, sizeMax_eq] at *
        try dsimp only at *
        first | contradiction | (exfalso; omega) | omega)

private theorem beq_append_singleton (a b : List UInt8) (x y : UInt8) (hl : a.length = b.length) :
    (a ++ [x] == b ++ [y]) = ((a == b) && (x == y)) := by
  by_cases hab : a = b
  · subst hab
    by_cases hxy : x = y
    · subst hxy; simp
    · simp
  · have hne : a ++ [x] ≠ b ++ [y] := fun h => hab (List.append_inj_left h hl)
    have h1 : (a ++ [x] == b ++ [y]) = false := beq_false_of_ne hne
    have h2 : (a == b) = false := beq_false_of_ne hab
    simp [h1, h2]

-- Compare `ext` against `p[off..<off + ext.len]`.
private mp def sliceEqAt (p ext : &[UInt8]) (off : usize)
    requires off + ext.len ≤ p.len
    ensures result = ((p.toList.drop off).take ext.len == ext.toList) : Bool := do
  let mut eq := true
  let mut idx : usize := 0
  for b in ext
      invariant pref _ =>
        idx' = pref.length ∧
        eq' = ((p.toList.drop off).take pref.length == ext.toList.take pref.length) do
    if p[off + idx] != b then
      eq := false
    idx := idx + 1
  return eq

mp prove sliceEqAt by
  mp_vcgen
  all_goals try exact trivial
  all_goals try have hsp := Range.split_usize hsplit
  case loop_entry.b => exact ⟨rfl, by simp⟩
  case loop_step.b.then | loop_step.b.else =>
    have hlt : pref.length < ext.toList.length := by have := hsp.2; omega
    have _hpre : off + ext.toList.length ≤ p.toList.length := by
      have hp := h_pre; simp only [sliceEqAt.Pre, Slice.len] at hp; exact hp.1
    have hbi : ext.toVector[b]'(by omega) = ext.toList[pref.length]'(by omega) := by
      simp [Slice.toVector, hsp.1]
    rcases hinv with ⟨hidx, heq⟩
    have hpi : p.toVector[off + idx']'(by omega) =
        (p.toList.drop off)[pref.length]'(by simp; omega) := by
      simp [Slice.toVector, List.getElem_drop, hidx]
    refine ⟨by simp [hidx], ?_⟩
    simp only [List.length_append, List.length_singleton, List.take_add_one,
      List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show pref.length < (p.toList.drop off).length by simp; omega),
      Option.toList_some]
    have hlenEq : ((p.toList.drop off).take pref.length).length =
        (ext.toList.take pref.length).length := by
      simp only [List.length_take, List.length_drop]
      omega
    rw [beq_append_singleton _ _ _ _ hlenEq]
    simp only [Nat.zero_add, hbi, hpi, bne_iff_ne, ne_eq] at *
    try simp_all [beq_iff_eq]
  case loop_exit.b =>
    unfold sliceEqAt.Post
    rw [range_usize_length, List.take_length] at hinv
    exact hinv.2
  all_goals
    have := p.bounded
    have := ext.bounded
    try have _hidx := hinv.1
    try have _hlt : pref.length < ext.toList.length := by have := hsp.2; omega
    try dsimp at *
    simp only [sliceEqAt.Pre, Slice.len, Scalar.toNat, id_eq, Scalar.bound, sizeMax_eq] at *
    first | contradiction | (exfalso; omega) | omega

-- Check whether `p` is a non-empty safe relative path whose basename has file extension `ext`.
public mp def hasExtension (p ext : &[UInt8])
    ensures result = hasExtensionSpec p.toList ext.toList : Bool := do
  if !isValidExt ext then
    return false
  match basenameSpan p with
  | err _ => return false
  | ok sp =>
    if sp.len ≤ ext.len then
      return false
    if sp.len - ext.len ≤ 1 then
      return false
    let dotPos := sp.start + (sp.len - ext.len - 1)
    if p[dotPos] != dotByte then
      return false
    return sliceEqAt p ext (dotPos + 1)

private theorem isValidExt_of_reborrow {ext x : Slice UInt8} {r : Bool}
    (hx : if 0 = 0 ∧ ext.toList.length = ext.toList.length then x.toList = ext.toVector.toList
          else x.toList = (ext.toVector.toList.drop 0).take ext.toList.length)
    (hp : isValidExt.Post x r) : r = isValidExtSpec ext.toList := by
  rw [← slice_reborrow_eq hx]; exact hp

private theorem basenameSpan_of_reborrow {p x : Slice UInt8} {res : Result Unit PathSpan}
    (hx : if 0 = 0 ∧ p.toList.length = p.toList.length then x.toList = p.toVector.toList
          else x.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hp : basenameSpan.Post x res) :
    (∀ sp, res = ok sp →
        sp.start + sp.len ≤ p.toList.length ∧
          basenameSpec p.toList = some ((p.toList.drop sp.start).take sp.len)) ∧
      (res = err () → basenameSpec p.toList = none) := by
  have heq := slice_reborrow_eq hx
  simpa [basenameSpan.Post, heq, Slice.len] using hp

private theorem sliceEqAt_of_reborrow {p ext xp xe : Slice UInt8} {off : usize} {r : Bool}
    (hxp : if 0 = 0 ∧ p.toList.length = p.toList.length then xp.toList = p.toVector.toList
           else xp.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hxe : if 0 = 0 ∧ ext.toList.length = ext.toList.length then xe.toList = ext.toVector.toList
           else xe.toList = (ext.toVector.toList.drop 0).take ext.toList.length)
    (hp : sliceEqAt.Post xp xe off r) :
    r = ((p.toList.drop off).take ext.toList.length == ext.toList) := by
  have ep := slice_reborrow_eq hxp
  have ee := slice_reborrow_eq hxe
  simpa [sliceEqAt.Post, ep, ee, Slice.len] using hp

private theorem sliceEqAt_pre_of_reborrow {p ext xp xe : Slice UInt8} {off : usize}
    (hxp : if 0 = 0 ∧ p.toList.length = p.toList.length then xp.toList = p.toVector.toList
           else xp.toList = (p.toVector.toList.drop 0).take p.toList.length)
    (hxe : if 0 = 0 ∧ ext.toList.length = ext.toList.length then xe.toList = ext.toVector.toList
           else xe.toList = (ext.toVector.toList.drop 0).take ext.toList.length)
    (hle : off + ext.toList.length ≤ p.toList.length) :
    sliceEqAt.Pre xp xe off := by
  have ep := slice_reborrow_eq hxp
  have ee := slice_reborrow_eq hxe
  have hp := p.bounded
  simp only [sliceEqAt.Pre, ep, ee, Slice.len, sizeMax_eq] at *
  exact ⟨hle, by omega⟩

mp prove hasExtension by
  mp_vcgen
  all_goals try exact trivial
  all_goals try exact ⟨by omega, p.bounded⟩
  all_goals try exact ⟨by omega, ext.bounded⟩
  all_goals
    try (
      fail_if_success unfold hasExtension.Post
      have _hp := p.bounded
      have _he := ext.bounded
      try (have hbs := basenameSpan_of_reborrow (by assumption) h_basenameSpan
           obtain ⟨_, _⟩ := hbs.1 _ (by assumption))
      mp_split_hyps
      try dsimp only at *
      try simp only [sliceEqAt.Pre, Slice.len]
      try simp only [sizeMax_eq] at _hp _he
      try simp only [Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq,
        decide_eq_true_eq, Nat.zero_add, and_self, ↓reduceIte, slice_toVector_toList] at *
      first
        | (simp_all only []; done)
        | (simp_all only []; omega)
        | contradiction
        | (exfalso; omega)
        | omega
        | (focus (repeat' apply And.intro); all_goals omega)
        | grind [Slice.bounded, Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq,
            sliceEqAt.Pre, Slice.len, slice_toVector_toList]
        | (exfalso; grind [Slice.bounded, Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq,
            Slice.len, slice_toVector_toList]))
  case pre.Millipede.Lib.Path.sliceEqAt.else.basenameSpan_ok.else.else.else =>
    have hbs := basenameSpan_of_reborrow (by assumption) h_basenameSpan
    obtain ⟨hbd, _⟩ := hbs.1 _ (by assumption)
    exact sliceEqAt_pre_of_reborrow (by assumption) (by assumption)
      (by simp only [decide_eq_true_eq] at h_else_2 h_else_3; omega)
  case post.then =>
    unfold hasExtension.Post hasExtensionSpec
    have hbad : isValidExtSpec ext.toList = false := by
      rw [← isValidExt_of_reborrow (by assumption) h_isValidExt]; exact eq_false_of_bang h_then
    simp [hbad]
  case post.else.basenameSpan_err =>
    unfold hasExtension.Post hasExtensionSpec
    have hv : isValidExtSpec ext.toList = true := by
      rw [← isValidExt_of_reborrow (by assumption) h_isValidExt]; exact eq_true_of_not_bang h_else
    have hbs := basenameSpan_of_reborrow (by assumption) h_basenameSpan
    have hnone := hbs.2 (by assumption)
    simp [hv, hnone]
  case post.else.basenameSpan_ok.then | post.else.basenameSpan_ok.else.then =>
    unfold hasExtension.Post hasExtensionSpec
    generalize ‹PathSpan› = sp at *
    have hv : isValidExtSpec ext.toList = true := by
      rw [← isValidExt_of_reborrow (by assumption) h_isValidExt]; exact eq_true_of_not_bang h_else
    have hbs := basenameSpan_of_reborrow (by assumption) h_basenameSpan
    obtain ⟨hbd, hbase⟩ := hbs.1 _ (by assumption)
    have hblen : ((p.toList.drop sp.start).take sp.len).length = sp.len := by simp; omega
    have hle : sp.len ≤ ext.toList.length + 1 := by
      simp only [decide_eq_true_eq] at *; omega
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbase, hblen]
    simp [hle]
  case post.else.basenameSpan_ok.else.else.then =>
    unfold hasExtension.Post hasExtensionSpec
    generalize ‹PathSpan› = sp at *
    have hv : isValidExtSpec ext.toList = true := by
      rw [← isValidExt_of_reborrow (by assumption) h_isValidExt]; exact eq_true_of_not_bang h_else
    have hbs := basenameSpan_of_reborrow (by assumption) h_basenameSpan
    obtain ⟨hbd, hbase⟩ := hbs.1 _ (by assumption)
    have hblen : ((p.toList.drop sp.start).take sp.len).length = sp.len := by simp; omega
    have hgt : ¬ (sp.len ≤ ext.toList.length + 1) := by
      simp only [decide_eq_true_eq] at *; omega
    have hdotNe : p.toList[sp.start + (sp.len - ext.toList.length - 1)]'(by omega) ≠ dotByte := by
      simpa [Slice.toVector, bne_iff_ne] using h_then
    have hget : ((p.toList.drop sp.start).take sp.len)[sp.len - ext.toList.length - 1]? =
        some (p.toList[sp.start + (sp.len - ext.toList.length - 1)]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by rw [hblen]; omega), List.getElem_take, List.getElem_drop]
    simp [hv, hbase, hblen, hgt, hget, hdotNe]
  case post.else.basenameSpan_ok.else.else.else =>
    unfold hasExtension.Post hasExtensionSpec
    generalize ‹PathSpan› = sp at *
    have hv : isValidExtSpec ext.toList = true := by
      rw [← isValidExt_of_reborrow (by assumption) h_isValidExt]; exact eq_true_of_not_bang h_else
    have hbs := basenameSpan_of_reborrow (by assumption) h_basenameSpan
    obtain ⟨hbd, hbase⟩ := hbs.1 _ (by assumption)
    have hblen : ((p.toList.drop sp.start).take sp.len).length = sp.len := by simp; omega
    have hgt : ¬ (sp.len ≤ ext.toList.length + 1) := by
      simp only [decide_eq_true_eq] at *; omega
    have hdotEq : p.toList[sp.start + (sp.len - ext.toList.length - 1)]'(by omega) = dotByte := by
      simpa [Slice.toVector, bne_iff_ne, dotByte, Nat.zero_add] using h_else_4
    have hget : ((p.toList.drop sp.start).take sp.len)[sp.len - ext.toList.length - 1]? =
        some dotByte := by
      rw [List.getElem?_eq_getElem (by rw [hblen]; omega), List.getElem_take, List.getElem_drop, hdotEq]
    have hdropEq : ((p.toList.drop sp.start).take sp.len).drop (sp.len - ext.toList.length) =
        (p.toList.drop (sp.start + (sp.len - ext.toList.length - 1) + 1)).take ext.toList.length := by
      rw [List.drop_take, List.drop_drop, show sp.start + (sp.len - ext.toList.length - 1) + 1 =
        sp.start + (sp.len - ext.toList.length) by omega,
        show sp.len - (sp.len - ext.toList.length) = ext.toList.length by omega]
    have hse := sliceEqAt_of_reborrow (by assumption) (by assumption) h_sliceEqAt
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbase, hblen, hgt, hget,
      beq_self_eq_true, Bool.true_and, hdropEq, hse]

end Millipede.Lib.Path

mp unit
