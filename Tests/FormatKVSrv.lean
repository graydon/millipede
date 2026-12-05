module

public import Tests.FormatKV
public import Millipede.Meta.EmitMod
public import Millipede.Meta.EmitUnit
public import Millipede.Top.BuildOne
public import Examples.Format.ServeCode
meta import Tests.FormatKV
meta import Millipede.Meta.EmitMod
meta import Millipede.Meta.EmitUnit
meta import Millipede.Top.BuildOne
meta import Examples.Format.ServeCode
-- A proof below unfolds functions of these modules.
import all Examples.Format.ServeCode

@[expose] public section

/-!
# A key-value server over the formats of Tests/FormatKV.lean

The program `kvsrv` reads its whole input (at most 256 bytes) into a buffer, then answers one
request per step and writes the response, and it exits with 0 at the end of the input and with 1
at the first malformed request. Building this file writes the image `.lake/kvsrv-x64`, which
`scripts/check/format-check.sh` runs on sample and generated inputs.

The server is one of the servers of Examples/Format/Serve.lean, and it shares their code for
reading and for the system calls. Its answer to one request is `fmtAnswer reqFmt respFmt kvServe`,
where `kvServe` answers a request value from the store's slots. The contract of `handle` says
that it answers the request at the position as that answer does. The contract of `srvStep` is
about events: it keeps the bounds `SrvInv`, which are also the program's root invariant, and
makes one step of the protocol (`Serve.StepSpec`) as the root's `view` sees it, a read, the write
of the response or an exit. It is proved from the contracts of `fill` and `handle`, and the
bounds also of a run from a world that has exited (`srvStep.halt`), so `mp program` proves the
root invariant from the contract. From it
`mp program` derives `kvsrv.reach`, and Tests/KVRefine.lean proves from that alone that the
server's trace is the one of an abstract key-value store, for every oracle.
-/

namespace Millipede.Tests.FormatKV

open Millipede Millipede.Format Millipede.Format.Serve Std.WP

set_option experimental.vcgen true

/-- An entry of the store. -/
structure Entry where
  used : UInt64
  key : LBytes 16
  val : LBytes 32
deriving Data

instance : Inhabited Entry := ⟨⟨0, ⟨0, Vector.replicate 16 0⟩, ⟨0, Vector.replicate 32 0⟩⟩⟩

set_option mp.autoSpec false in
/-- Whether two keys are equal. -/
mp def keyEq (a : &LBytes 16) (b : &LBytes 16)
    requires a.len ≤ 16 ∧ b.len ≤ 16
    ensures result = decide (a.bytes = b.bytes) : Bool := do
  if a.len != b.len then return false
  let mut eq := true
  for i in 0...<min a.len 16 do
    if a.data[i] != b.data[i] then eq := false
  eq

mp prove keyEq.spec := by
  intro a b
  vcgen [keyEq] invariants
  · fun done _ eq => eq = decide (∀ j < done.length, j < a.len.toNat → vget a.data j 0 = vget b.data j 0)
  case vc1 => simp
  case vc2 hpre heq ih =>
    subst ih
    simp only [decide_eq_decide, LBytes.bytes_eq_iff hpre.1 hpre.2, List.length_range, heq, true_and]
    exact ⟨fun h j hj => h j (by omega) hj, fun h j _ hj => h j hj⟩
  case vc9 hpre hne => simp [LBytes.bytes_eq_iff hpre.1 hpre.2, hne]
  case vc3 =>
    rename_i A hpre heq pref cur suff hr ih _ hc hne
    obtain ⟨rfl, _⟩ := range_split hr
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    subst ih
    simp only [List.length_append, List.length_singleton, decide_eq_decide,
      UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at hne ⊢
    have : vget A.data pref.length default = vget b.data pref.length default := by simpa using hne
    exact ⟨fun h j hj hja => if e : j = pref.length then e ▸ this else h j (by omega) hja,
      fun h j hj hja => h j (by omega) hja⟩
  case vc4 =>
    rename_i hpre heq pref cur suff hr e ih _ hc hne
    obtain ⟨rfl, _⟩ := range_split hr
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    subst ih
    simp only [List.length_append, List.length_singleton,
      UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at hne ⊢
    have : vget a.data pref.length default ≠ vget b.data pref.length default := by simpa using hne
    simp only [Bool.false_eq, decide_eq_false_iff_not]
    exact fun h => this (h _ (by omega) hc)
  case vc5 =>
    rename_i hpre heq pref cur suff hr e ih _ hc
    obtain ⟨rfl, _⟩ := range_split hr
    rw [Lib.Slice.ofNat_lt_iff _ (by omega)] at hc
    subst ih
    simp only [decide_eq_decide, List.length_range]
    exact ⟨fun h j _ hja => h j (by omega) hja, fun h j _ hja => h j (by omega) hja⟩
  all_goals
    obtain ⟨h1, -⟩ := ‹_ ∧ _›
    exact absurd h1 (by simpa [UInt64.le_iff_toNat_le] using ‹¬ _ ≤ 16›)

/-! ## The store as the specification sees it -/

/-- A slot of the store: the key and the value of a used entry, or nothing. -/
abbrev Slot := Option (List UInt8 × List UInt8)

/-- The slot an entry stands for. -/
def Entry.slot (e : Entry) : Slot := if e.used = 1 then some (e.key.bytes, e.val.bytes) else none

/-- The slots of the store. -/
def absTab (t : Arr Entry 4) : List Slot := t.toList.map Entry.slot

/-- Every entry's key and value are within their bounds. -/
def TabOk (t : Arr Entry 4) : Prop :=
  ∀ j < 4, (vget t j default).key.len.toNat ≤ 16 ∧ (vget t j default).val.len.toNat ≤ 32

/-- The index of the first slot that holds the key `k`, or the number of slots. -/
def lookup (st : List Slot) (k : List UInt8) : Nat := st.findIdx fun s => s.any (·.1 == k)

/-- The index of the first free slot, or the number of slots. -/
def freeAt (st : List Slot) : Nat := st.findIdx Option.isNone

/-- The first index of a vector's elements that satisfies `p`, from where the search stopped. -/
theorem findIdx_toList {α β : Type} [Inhabited α] {n : Nat} (t : Vector α n) (f : α → β) (p : β → Bool)
    {i : Nat} (hi : i ≤ n) (hfound : i < n → p (f (vget t i default)) = true)
    (hbefore : ∀ j < i, p (f (vget t j default)) = false) : (t.toList.map f).findIdx p = i := by
  by_cases h : i < n
  · rw [List.findIdx_eq (by simpa using h)]
    refine ⟨by simpa [vget, h] using hfound h, fun j hj => ?_⟩
    simpa [vget, show j < n by omega] using hbefore j hj
  · refine (List.findIdx_eq_length.mpr fun x hx => ?_).trans (by simp; omega)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_map, Vector.length_toList] at hj
    simpa [vget, hj] using hbefore j (by omega)

/-- Entry `j` is used and holds the key `k`. -/
def Hit (t : Arr Entry 4) (k : List UInt8) (j : Nat) : Prop :=
  (vget t j default).used = 1 ∧ (vget t j default).key.bytes = k

theorem Entry.slot_any (e : Entry) (k : List UInt8) :
    (e.slot.any fun s => s.1 == k) = decide (e.used = 1 ∧ e.key.bytes = k) := by
  unfold Entry.slot; split <;> simp_all [Bool.beq_eq_decide_eq]

theorem lookup_eq {t : Arr Entry 4} {k : List UInt8} {i : Nat} (hi : i ≤ 4)
    (hf : i < 4 → Hit t k i) (hb : ∀ j < i, ¬ Hit t k j) : lookup (absTab t) k = i :=
  findIdx_toList t Entry.slot _ hi (fun h => by simpa [Entry.slot_any, Hit] using hf h)
    (fun j hj => by simpa [Entry.slot_any, Hit] using hb j hj)

set_option mp.autoSpec false in
/-- The index of the used entry with key `k`, or 4. -/
mp def find (t : &Arr Entry 4) (k : &LBytes 16) requires TabOk t ∧ k.len ≤ 16
    ensures result = lookup (absTab t) k.bytes : UInt64 := do
  for i in 0...<4 do
    if t[i].used == 1 && keyEq (&t[i].key) (&k) then return i.toUInt64
  return 4

mp prove find.spec := by
  intro t k
  vcgen [find] invariants
  · fun done _ st => (st.2.1 = false → ∀ j < done.length, ¬ Hit t k.bytes j) ∧
      (st.2.1 = true → st.2.2.1.toNat < 4 ∧ Hit t k.bytes st.2.2.1.toNat ∧
        ∀ j < st.2.2.1.toNat, ¬ Hit t k.bytes j)
  all_goals dsimp only at *
  case vc1 => simp
  case vc2 hpre fl v ih hfl =>
    obtain ⟨hlt, hhit, hb⟩ := ih.2 hfl
    exact (lookup_eq (by omega) (fun _ => hhit) hb).symm
  case vc3 hpre fl v ih hfl =>
    have := ih.1 (by simpa using hfl)
    exact (lookup_eq (i := 4) (by omega) (by omega) (by simpa using this)).symm
  case vc9 hpre pref cur suff hr fl v ih hfl =>
    exact ⟨fun h => absurd h hfl, ih.2⟩
  case vc4 hpre pref cur suff hr _ fl v _ ih hfl hu =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega)] at *
    exact ⟨(hpre.1 _ hlt).1, hpre.2⟩
  case vc5 hpre pref cur suff hr _ fl v _ ih hfl hu e _ he hit =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega), List.length_append,
      List.length_singleton] at *
    subst he
    exact ⟨by simp, fun _ => ⟨hlt, ⟨hu, by simpa using hit⟩, ih.1 hfl⟩⟩
  case vc6 hpre pref cur suff hr _ fl v _ ih hfl hu e _ he hit =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega), List.length_append,
      List.length_singleton] at *
    subst he
    refine ⟨fun _ j hj => ?_, fun h => absurd h (by simp [hfl])⟩
    by_cases e : j = pref.length
    · subst e; exact fun h => hit (by simpa using h.2)
    · exact ih.1 hfl j (by omega)
  case vc7 hpre pref cur suff hr _ fl v _ ih hfl hu h => simp at h
  case vc8 hpre pref cur suff hr _ fl v _ ih hfl hu _ =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega), List.length_append,
      List.length_singleton] at *
    refine ⟨fun _ j hj => ?_, fun h => absurd h (by simp [hfl])⟩
    by_cases e : j = pref.length
    · subst e; exact fun h => hu h.1
    · exact ih.1 hfl j (by omega)

/-- Entry `j` is free. -/
def Free (t : Arr Entry 4) (j : Nat) : Prop := (vget t j default).used ≠ 1

theorem freeAt_eq {t : Arr Entry 4} {i : Nat} (hi : i ≤ 4) (hf : i < 4 → Free t i)
    (hb : ∀ j < i, ¬ Free t j) : freeAt (absTab t) = i :=
  findIdx_toList t Entry.slot _ hi (fun h => by simpa [Entry.slot, Free] using hf h)
    (fun j hj => by simpa [Entry.slot, Free] using hb j hj)

set_option mp.autoSpec false in
/-- The index of an unused entry, or 4. -/
mp def freeSlot (t : &Arr Entry 4) ensures result = freeAt (absTab t) : UInt64 := do
  for i in 0...<4 do
    if t[i].used != 1 then return i.toUInt64
  return 4

mp prove freeSlot.spec := by
  intro t
  vcgen [freeSlot] invariants
  · fun done _ st => (st.2.1 = false → ∀ j < done.length, ¬ Free t j) ∧
      (st.2.1 = true → st.2.2.1.toNat < 4 ∧ Free t st.2.2.1.toNat ∧ ∀ j < st.2.2.1.toNat, ¬ Free t j)
  all_goals dsimp only at *
  case vc1 => simp
  case vc2 _ fl v _ ih hfl =>
    obtain ⟨hlt, hfree, hb⟩ := ih.2 hfl
    exact (freeAt_eq (by omega) (fun _ => hfree) hb).symm
  case vc3 _ fl v _ ih hfl =>
    exact (freeAt_eq (i := 4) (by omega) (by omega) (by simpa using ih.1 (by simpa using hfl))).symm
  case vc6 _ fl v _ ih hfl => exact ⟨fun h => absurd h hfl, ih.2⟩
  case vc4 pref cur suff hr _ fl v _ ih hfl hu =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega), List.length_append,
      List.length_singleton] at *
    refine ⟨fun _ j hj => ?_, fun h => absurd h (by simp [hfl])⟩
    by_cases e : j = pref.length
    · subst e; exact fun h => h hu
    · exact ih.1 hfl j (by omega)
  case vc5 pref cur suff hr _ fl v _ ih hfl hu =>
    obtain ⟨rfl, hlt⟩ := range_split hr
    simp only [UInt64.toNat_ofNat_of_lt' (show pref.length < 2 ^ 64 by omega), List.length_append,
      List.length_singleton] at *
    exact ⟨by simp, fun _ => ⟨hlt, hu, ih.1 hfl⟩⟩

/-! ## One request -/

/-- A response value: the request's id, then the status and its arm. -/
def respVal (id status : Nat) (v : Val) : Val := .pair (.num id) (.tag status v)

/-- The answer to a request value from the slots `st`, with the slots after it. A get (1) answers
the value of the key or the error code 2, a put (2) stores the value in the key's slot or else in
the first free slot and answers nothing, or the error code 1 when the store is full, and a delete
(3) frees the key's slot and answers nothing, or the error code 2. -/
def kvServe (st : List Slot) : Val → List Slot × Val
  | .pair (.num id) (.tag 1 (.bytes k)) =>
    match st[lookup st k]? with
    | some (some (_, v)) => (st, respVal id 0 (.bytes v))
    | _ => (st, respVal id 2 (.num 2))
  | .pair (.num id) (.tag 2 (.pair (.bytes k) (.bytes v))) =>
    let i := lookup st k
    let j := if i < st.length then i else freeAt st
    if j < st.length then (st.set j (some (k, v)), respVal id 1 .unit)
    else (st, respVal id 2 (.num 1))
  | .pair (.num id) (.tag 3 (.bytes k)) =>
    let i := lookup st k
    if i < st.length then (st.set i none, respVal id 1 .unit) else (st, respVal id 2 (.num 2))
  | _ => (st, .unit)

/-- A request the server answers: a value of `reqFmt` whose byte strings are within their
bounds. -/
def ReqOk (q : KReq) : Prop :=
  reqFmt.ok q.toVal = true ∧ q.key.len.toNat ≤ 16 ∧ (q.op.toNat = 2 → q.val.len.toNat ≤ 32)

/-- A request of `reqFmt` has an id of two bytes and the operation 1, 2 or 3. -/
theorem ReqOk.cases {q : KReq} (h : reqFmt.ok q.toVal = true) :
    q.id.toNat < 65536 ∧ (q.op.toNat = 1 ∨ q.op.toNat = 2 ∨ q.op.toNat = 3) := by
  simp only [reqFmt, Fmt.ok, Fmt.okT, KReq.toVal, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by simpa using h.1, ?_⟩
  by_cases h1 : q.op.toNat = 1; · exact Or.inl h1
  by_cases h2 : q.op.toNat = 2; · exact Or.inr (Or.inl h2)
  by_cases h3 : q.op.toNat = 3; · exact Or.inr (Or.inr h3)
  simp [h1, h2, h3] at h

/-- A response whose fields are in range is a value of `respFmt`. -/
theorem KResp.ok_of {r : KResp} (hi : r.id.toNat < 65536) (hs : r.status.toNat ≤ 2)
    (hc : r.code.toNat < 256) (hv : r.val.len.toNat ≤ 32) : respFmt.ok r.toVal = true := by
  have : r.status.toNat = 0 ∨ r.status.toNat = 1 ∨ r.status.toNat = 2 := by omega
  rcases this with h | h | h <;>
    simp [respFmt, valFmt, Fmt.ok, Fmt.okT, KResp.toVal, LBytes.toVal, h, hi, hc] <;> omega

@[simp] theorem absTab_length (t : Arr Entry 4) : (absTab t).length = 4 := by simp [absTab]

theorem absTab_getElem? {t : Arr Entry 4} {j : Nat} (h : j < 4) :
    (absTab t)[j]? = some (vget t j default).slot := by
  simp [absTab, vget, h]

theorem absTab_vset {t : Arr Entry 4} {j : Nat} {e : Entry} (h : j < 4) :
    absTab (vset t j e) = (absTab t).set j e.slot := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [absTab_length] at h1
  simp only [absTab, vset, h, ↓reduceDIte, List.getElem_map, Vector.getElem_toList, List.getElem_set,
    Vector.getElem_set]
  split <;> rfl

theorem TabOk.vset {t : Arr Entry 4} {j : Nat} {e : Entry} (ht : TabOk t) (hk : e.key.len.toNat ≤ 16)
    (hv : e.val.len.toNat ≤ 32) : TabOk (vset t j e) := by
  intro i hi
  by_cases e' : j = i
  · subst e'; simp [vget_vset_same _ _ _ _ hi, hk, hv]
  · rw [vget_vset_ne _ _ _ _ _ e']; exact ht i hi

/-- The slot `lookup` finds holds the key. -/
theorem lookup_hit {t : Arr Entry 4} {k : List UInt8} (h : lookup (absTab t) k < 4) :
    Hit t k (lookup (absTab t) k) := by
  have hw : (absTab t).findIdx (fun s => s.any (·.1 == k)) < (absTab t).length := by
    simpa [lookup] using h
  have := List.findIdx_getElem (w := hw)
  simp only [absTab, List.getElem_map, Vector.getElem_toList, Entry.slot_any, decide_eq_true_eq] at this
  simp only [Hit, vget, dite_eq_left h]
  simpa [lookup, absTab] using this

theorem KReq.toVal_eq (q : KReq) : q.toVal = .pair (.num q.id.toNat) (.tag q.op.toNat
    (if q.op.toNat = 1 then .bytes q.key.bytes
      else if q.op.toNat = 2 then .pair (.bytes q.key.bytes) (.bytes q.val.bytes)
      else if q.op.toNat = 3 then .bytes q.key.bytes else .unit)) :=
  rfl

theorem KResp.toVal_eq (r : KResp) : r.toVal = respVal r.id.toNat r.status.toNat
    (if r.status.toNat = 0 then .bytes r.val.bytes else if r.status.toNat = 1 then .unit
      else if r.status.toNat = 2 then .num r.code.toNat else .unit) := rfl

set_option mp.autoSpec false in
/-- Answer the request `q` from the store `tab` into `resp`. -/
mp def serve (tab : &mut Arr Entry 4) (q : &KReq) (resp : &mut KResp)
    requires TabOk tab ∧ ReqOk q ∧ resp.val.len ≤ 32
    ensures TabOk tab' ∧ resp'.val.len ≤ 32 ∧ respFmt.ok resp'.toVal ∧
      (absTab tab', resp'.toVal) = kvServe (absTab tab) q.toVal : Unit := do
  let op := q.op
  let i := find (&tab) (&q.key)
  resp.id := q.id
  resp.code := 0
  if op == 1 then
    if i < 4 then
      resp.status := 0
      resp.val := tab[i.toUsize].val
    else
      resp.status := 2
      resp.code := 2
  else if op == 2 then
    let j := if i < 4 then i else freeSlot (&tab)
    if j < 4 then
      tab[j.toUsize] := { used := 1, key := q.key, val := q.val }
      resp.status := 1
    else
      resp.status := 2
      resp.code := 1
  else if i < 4 then
    let mut e := tab[i.toUsize]
    e.used := 0
    tab[i.toUsize] := e
    resp.status := 1
  else
    resp.status := 2
    resp.code := 2

mp prove serve.spec := by
  intro tab q resp
  vcgen [serve]
  case vc1 hpre => exact ⟨hpre.1, hpre.2.1.2.1⟩
  all_goals dsimp only at *
  all_goals simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at *
  case vc2 hpre i _ hi hop hlt =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, -⟩ := ReqOk.cases hq.1
    have hq1 : q.op.toNat = 1 := by simp [hop]
    rw [hi] at hlt
    obtain ⟨hu, hk⟩ := lookup_hit hlt
    rw [← hi] at hu hk hlt
    refine ⟨htab, (htab _ hlt).2, KResp.ok_of hid (by simp) (by simp) (htab _ hlt).2, ?_⟩
    simp only [KReq.toVal_eq, hq1, ↓reduceIte, kvServe]
    rw [← hi, absTab_getElem? hlt]
    simp [Entry.slot, hu, KResp.toVal_eq, LBytes.bytes]
  case vc3 hpre i _ hi hop hlt =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, -⟩ := ReqOk.cases hq.1
    have hq1 : q.op.toNat = 1 := by simp [hop]
    refine ⟨htab, hrv, KResp.ok_of hid (by simp) (by simp) hrv, ?_⟩
    simp only [KReq.toVal_eq, hq1, ↓reduceIte, kvServe]
    rw [← hi, List.getElem?_eq_none (by simp; omega)]
    simp [KResp.toVal_eq]
  case vc4 hpre i _ hi hop1 hop2 hlt _ =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, -⟩ := ReqOk.cases hq.1
    have hq2 : q.op.toNat = 2 := by simp [hop2]
    refine ⟨htab.vset hq.2.1 (hq.2.2 hq2), hrv, KResp.ok_of hid (by simp) (by simp) hrv, ?_⟩
    simp only [KReq.toVal_eq, hq2, Nat.reduceEqDiff, ↓reduceIte, kvServe, absTab_length]
    rw [← hi, ite_eq_left hlt, ite_eq_left hlt, absTab_vset hlt]
    simp [Entry.slot, KResp.toVal_eq, LBytes.bytes]
  case vc5 hlt hlt' => exact absurd hlt hlt'
  case vc6 hpre i _ hi hop1 hop2 j _ hj hlt hlt' =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, -⟩ := ReqOk.cases hq.1
    have hq2 : q.op.toNat = 2 := by simp [hop2]
    refine ⟨htab.vset hq.2.1 (hq.2.2 hq2), hrv, KResp.ok_of hid (by simp) (by simp) hrv, ?_⟩
    simp only [KReq.toVal_eq, hq2, Nat.reduceEqDiff, ↓reduceIte, kvServe, absTab_length]
    rw [← hi, ite_eq_right hlt, ← hj, ite_eq_left hlt', absTab_vset hlt']
    simp [Entry.slot, KResp.toVal_eq, LBytes.bytes]
  case vc7 hpre i _ hi hop1 hop2 j _ hj hlt hlt' =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, -⟩ := ReqOk.cases hq.1
    have hq2 : q.op.toNat = 2 := by simp [hop2]
    refine ⟨htab, hrv, KResp.ok_of hid (by simp) (by simp) hrv, ?_⟩
    simp only [KReq.toVal_eq, hq2, Nat.reduceEqDiff, ↓reduceIte, kvServe, absTab_length]
    rw [← hi, ite_eq_right hlt, ← hj, ite_eq_right hlt']
    simp [KResp.toVal_eq]
  case vc8 hpre i _ hi hop1 hop2 hlt =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, hops⟩ := ReqOk.cases hq.1
    have hq3 : q.op.toNat = 3 := by
      have : q.op.toNat ≠ 1 := fun h => hop1 (UInt64.toNat_inj.mp h)
      have : q.op.toNat ≠ 2 := fun h => hop2 (UInt64.toNat_inj.mp h)
      omega
    refine ⟨htab.vset (htab _ hlt).1 (htab _ hlt).2, hrv, KResp.ok_of hid (by simp) (by simp) hrv, ?_⟩
    simp only [KReq.toVal_eq, hq3, Nat.reduceEqDiff, ↓reduceIte, kvServe, absTab_length]
    rw [← hi, ite_eq_left hlt, absTab_vset hlt]
    simp [Entry.slot, KResp.toVal_eq]
  case vc9 hpre i _ hi hop1 hop2 hlt =>
    obtain ⟨htab, hq, hrv⟩ := hpre
    obtain ⟨hid, hops⟩ := ReqOk.cases hq.1
    have hq3 : q.op.toNat = 3 := by
      have : q.op.toNat ≠ 1 := fun h => hop1 (UInt64.toNat_inj.mp h)
      have : q.op.toNat ≠ 2 := fun h => hop2 (UInt64.toNat_inj.mp h)
      omega
    refine ⟨htab, hrv, KResp.ok_of hid (by simp) (by simp) hrv, ?_⟩
    simp only [KReq.toVal_eq, hq3, Nat.reduceEqDiff, ↓reduceIte, kvServe, absTab_length]
    rw [← hi, ite_eq_right hlt]
    simp [KResp.toVal_eq]

/-- A response whose value is within its bound is within `KResp.Bound`. -/
theorem KResp.bound_of_len {r : KResp} (h : r.val.len.toNat ≤ 32) : r.Bound := fun _ => h

/-- A value of `reqFmt` within the bounds `KReq.Bound` is a request the server answers. -/
theorem KReq.reqOk {q : KReq} (hok : reqFmt.ok q.toVal = true) (hb : q.Bound) : ReqOk q := by
  obtain ⟨-, hop⟩ := ReqOk.cases hok
  simp only [KReq.Bound, ← UInt64.toNat_inj, UInt64.reduceToNat] at hb
  exact ⟨hok, by omega, by omega⟩

/-- A request that `KReq.parseAt` accepted is one the server answers. -/
theorem KReq.parseAt_ok {N : Nat} {hN : N < 2 ^ 32} {s : Slots UInt8 N} {sl pos : UInt64} {q : KReq}
    (hpre : pos.toNat ≤ sl.toNat ∧ sl.toNat ≤ N ∧ ∀ k < sl.toNat, s.isFull k = true)
    (h : (KReq.parseAt N hN s sl pos q).run.fst = true) :
    ReqOk (KReq.parseAt N hN s sl pos q).run.snd.fst := by
  have hp := KReq.parseAt.post N hN s sl pos q hpre
  rw [h] at hp
  exact KReq.reqOk (hp.1.okT (by simpa using hpre.1)) (hp.2 rfl).2

/-- The handler's state, which it takes as one record: the position of the next request, the
store, and the current request and response. -/
structure KState where
  /-- The position of the next request in the input. -/
  pos : UInt64
  /-- The store. -/
  tab : Arr Entry 4
  /-- The request being answered. -/
  req : KReq
  /-- The response being written. -/
  resp : KResp
deriving Data

set_option mp.autoSafe false in
set_option mp.autoSpec false in
/-- Answer the request at `st.pos` in `s` from the store `st.tab`, and write the response at the
start of `out`; the result is the response's length, or 0 when no request parses. -/
mp def handle (s : &[UInt8; 256]) (st : &mut KState) (out : &mut [UInt8; 64])
    requires st.pos ≤ s.len ∧ TabOk st.tab ∧ st.resp.val.len ≤ 32 ∧ 37 ≤ out.len
    ensures TabOk st'.tab ∧ st'.resp.val.len ≤ 32 ∧ result ≤ 37 ∧
      (result ≠ 0 → st'.pos ≤ s.len) ∧
      Handled reqFmt respFmt kvServe (Slots.bytes s s.len) st.pos (absTab st.tab) result st'.pos
        (absTab st'.tab) out out' :
      UInt64 := do
  let ok := KReq.parseAt (&s) (&mut st.pos) (&mut st.req)
  if !ok then return 0
  serve (&mut st.tab) (&st.req) (&mut st.resp)
  let mut p : UInt64 := 0
  KResp.writeAt (&mut out) (&mut p) (&st.resp)
  p

mp prove handle.safe := by
  mp_auto [KReq.parseAt_ok, respFmt_maxSize, ReqOk, KResp.bound_of_len]

mp prove handle.spec := by
  intro s sl st out ol
  vcgen [handle]
  all_goals try dsimp only at *
  case vc1 hpre => exact ⟨hpre.1.1, hpre.2.1.1, hpre.2.1.2⟩
  case vc2 hpre ok q' p' _ hpost hfl =>
    subst hfl
    refine ⟨hpre.1.2.1, hpre.1.2.2.1, by simp, by simp, ?_⟩
    exact Handled.of_stop hpost.1
  case vc3 hpre ok q' p' _ hpost hfl =>
    have hok : ok = true := by simpa using hfl
    subst hok
    exact ⟨hpre.1.2.1, KReq.reqOk (hpost.1.okT (by simpa using hpre.1.1)) (hpost.2 rfl).2,
      hpre.1.2.2.1⟩
  case vc4 hpre ok q' p' _ hpost hfl _ resp' tab' _ hserve =>
    have := hpre.1.2.2.2
    exact ⟨⟨by simp [respFmt_maxSize]; omega, fun _ => hserve.2.1⟩, hpre.2.2⟩
  case vc5 hpre ok q' p' _ hpost hfl _ resp' tab' _ hserve _ p'' out' _ hw =>
    have hok : ok = true := by simpa using hfl
    subst hok
    obtain ⟨htab', hrv', hrok, heq⟩ := hserve
    obtain ⟨⟨hn, hwr⟩, -⟩ := hw
    have hlen := Fmt.write_length_le respFmt _ hrok
    rw [respFmt_maxSize] at hlen
    simp only [UInt64.toNat_zero, Nat.zero_add] at hn
    refine ⟨htab', hrv', by simp only [Fmt.write] at hlen; omega, fun _ => (hpost.2 rfl).1, ?_⟩
    refine Handled.of_contracts (by simpa using hpre.1.1) hpost.1
      ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩ ⟨by simpa using hn, hwr⟩ ?_
    apply List.ne_nil_of_length_pos
    simp only [KResp.toVal_eq, respVal, respFmt, Fmt.write, Fmt.writeT, List.length_append,
      encUint_length]
    omega

/-! ## The server -/

/-- The server's root: the input read so far and its length, whether the input has ended, the
handler's state, and the output buffer. -/
structure Srv where
  inb : Arr UInt8 256
  inLen : UInt64
  eof : UInt64
  st : KState
  out : Arr UInt8 64
deriving Data

/-- The bounds the server keeps. -/
def SrvInv (r : Srv) : Prop :=
  r.inLen.toNat ≤ 256 ∧ r.st.pos.toNat ≤ r.inLen.toNat ∧ TabOk r.st.tab ∧ r.st.resp.val.len.toNat ≤ 32

/-- The root as the protocol sees it, with the slots of the store as its state. -/
def view (r : Srv) : View (List Slot) :=
  ⟨r.inb.toList, r.inLen.toNat, r.st.pos.toNat, decide (r.eof ≠ 0), absTab r.st.tab⟩

theorem view_ok {r : Srv} (h : SrvInv r) : (view r).Ok := ⟨by simp [view], h.1, h.2.1⟩

set_option mp.autoSafe false in
set_option mp.autoSpec false in
/-- One step: read until the input ends, then answer one request; exit with 0 at the end of the
input and with 1 at a malformed request. Its contract keeps the bounds `SrvInv` and is one step of
the protocol, `StepSpec`. -/
mp def srvStep (r : &mut Srv) requires SrvInv r
    ensures SrvInv r' ∧ StepSpec (fmtAnswer reqFmt respFmt kvServe) oracle history (view r) events
      exited (view r') : Unit := do
  if r.eof == 0 then fill (&mut r.inb) (&mut r.inLen) (&mut r.eof)
  else if r.st.pos == r.inLen then
    let _ := srvExit 0
  else
    let n := r.inLen
    let m := handle (&r.inb[0...<n.toUsize]) (&mut r.st)
      (&mut r.out[0...<64])
    if m == 0 then
      r.st.pos := n
      let _ := srvExit 1
    else
      let _ := srvWrite 1 (&r.out[0...<m.toUsize])

/-- The precondition of `handle` in a step of the server. -/
theorem handle_pre {r : Srv} (h : SrvInv r) :
    (r.st.pos.toNat ≤ r.inLen.toNat ∧ TabOk r.st.tab ∧ r.st.resp.val.len.toNat ≤ 32 ∧ 37 ≤ (64 : UInt64).toNat) ∧
      (r.inLen.toNat ≤ 256 ∧ ∀ k < r.inLen.toNat, (vview r.inb 0 r.inLen.toNat).isFull k = true) ∧
      (64 : UInt64).toNat ≤ 64 ∧ ∀ k < (64 : UInt64).toNat, (vview r.out 0 64).isFull k = true := by
  obtain ⟨hl, hp, htab, hrv⟩ := h
  simp only [vview_isFull, UInt64.reduceToNat]
  exact ⟨⟨hp, htab, hrv, by decide⟩, ⟨hl, fun k hk => by simp; omega⟩, by decide, fun k hk => by simp; omega⟩

/-- A response fits the output buffer. -/
theorem handle_le {r : Srv} (h : SrvInv r) :
    (handle (vview r.inb 0 r.inLen.toNat) r.inLen r.st (vview r.out 0 64) 64).run.fst.toNat ≤ 64 := by
  have := (handle.post (vview r.inb 0 r.inLen.toNat) r.inLen r.st
    (vview r.out 0 64) 64 (handle_pre h)).2.2.1
  omega

-- `mp_auto` would pass `fill.post`, a contract about events, to `grind`, which rejects it, so
-- the obligations are discharged by `mp_safe` with the other callees' contracts.
mp prove srvStep.safe := by
  mp_safe [srvStep, fill.Safe', fill.req, handle.Safe', handle.req, handle.exp_denote, Lens.fst,
    Lens.snd] using fill.Safe', handle.Safe' grind [SrvInv, TabOk, handle_le, handle.post]

#guard_msgs (drop info) in
mp prove srvStep.spec := by
  intro oracle r; mp_history; rename_i hinv
  vcgen [srvStep]
  all_goals subst_vars
  case vc1 heof =>
    refine ⟨fun _ => ⟨hinv.1, fun x evs e hE => ?_⟩, fun h => absurd h (by simp)⟩
    obtain ⟨rfl, rfl, h1, h2, hR⟩ := hE
    simp only [binderNameHint]; vcgen
    have := hinv.2.1
    have heof' : r.eof = 0 := by simpa using heof
    refine ⟨_, rfl, ⟨h2, by dsimp only; omega, hinv.2.2⟩, ?_⟩
    simp only [StepSpec, view, heof', ne_eq, not_true_eq_false, decide_false, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial, hR.view (p := r.st.pos.toNat) (p' := r.st.pos.toNat)
      (s := absTab r.st.tab) (s' := absTab r.st.tab) heof'⟩
  case vc2 heof hpos =>
    refine ⟨_, rfl, hinv, ?_⟩
    have heof' : r.eof ≠ 0 := by simpa using heof
    simp [StepSpec, view, heof', hpos]; rfl
  all_goals
    rename_i heof hpos hm
    have hh := handle.post _ r.inLen r.st _ 64 (handle_pre hinv)
    generalize (handle (vview r.inb 0 r.inLen.toNat) r.inLen r.st
      (vview r.out 0 64) 64).run = R at hh hm ⊢
    obtain ⟨n, out', resp', tab', q', pos', u⟩ := R
    obtain ⟨htab', hrv', hle, hpos', hH⟩ := hh
    simp only [Slots.bytes_vview r.inb hinv.1, Handled] at hH
    have heof' : r.eof ≠ 0 := by simpa using heof
    have hpos'' : r.st.pos.toNat ≠ r.inLen.toNat := fun e => hpos (UInt64.toNat_inj.mp e)
    dsimp only at hm hpos' hle ⊢
    simp only [StepSpec, view, View.inp, heof', hpos'', ne_eq, not_false_eq_true, decide_true,
      Bool.true_eq_false, ↓reduceIte, World.call_mk_exit, World.call_mk_live]
  case vc3 =>
    refine ⟨_, rfl, ⟨hinv.1, by simp, htab', hrv'⟩, ?_⟩
    split
    · exact ⟨rfl, trivial⟩
    · rename_i hk; rw [hk] at hH
      exact absurd (List.eq_nil_of_length_eq_zero (by simp [← hH.1, hm])) hH.2.1
  case vc4 =>
    refine ⟨_, rfl, ⟨hinv.1, hpos' hm, htab', hrv'⟩, ?_⟩
    split
    · rename_i hk; rw [hk] at hH; exact absurd hH hm
    · rename_i st w rest hk
      rw [hk] at hH
      obtain ⟨hn, hne, rfl, hw, hrest⟩ := hH
      simp only [fmtAnswer] at hk
      split at hk
      · cases hk
      · rename_i v rest' hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨-, rfl, rfl⟩ := hk
        refine ⟨?_, by trivial, by trivial, by trivial, ?_⟩
        · rw [vrange, List.drop_zero, hn, vunview_take hw (by omega) (by decide)]; rfl
        · obtain ⟨-, pre, he, -⟩ := Fmt.parse_sound hp
          exact drop_eq_of_length he hrest

-- From a halted world the contract of `fill`, which is about events, says nothing of the
-- buffer, so the bounds are proved with `fill` unfolded and the contract of the handler.
mp prove srvStep.halt := by
  intro oracle r
  have hpre := handle_pre (r := r)
  vcgen [srvStep, fill]
  all_goals
    have hh := handle.post _ r.inLen r.st _ 64 (hpre ‹SrvInv r ∧ _›.1)
    grind [SrvInv]

/-- An empty byte string. -/
mp def LBytes.empty16 : LBytes 16 := { len := 0, data := Vector.replicate 16 0 }
/-- An empty byte string. -/
mp def LBytes.empty32 : LBytes 32 := { len := 0, data := Vector.replicate 32 0 }

/-- The handler's initial state: no input read, an empty store, and an empty request and
response. -/
mp def kState0 : KState :=
  { pos := 0, tab := Vector.replicate 4 { used := 0, key := LBytes.empty16, val := LBytes.empty32 },
    req := { id := 0, op := 0, key := LBytes.empty16, val := LBytes.empty32 },
    resp := { id := 0, status := 0, val := LBytes.empty32, code := 0 } }

set_option mp.autoSpec false in
/-- The initial root. -/
mp def srvInit ensures SrvInv result : Srv :=
  { inb := Vector.replicate 256 0, inLen := 0, eof := 0, st := kState0,
    out := Vector.replicate 64 0 }

mp prove srvInit.spec := by
  vcgen [srvInit, kState0, LBytes.empty16, LBytes.empty32]
  simp only [SrvInv, TabOk, vget]
  exact ⟨by decide, by decide, fun j hj => by simp [hj], by decide⟩

mp program kvsrv (root : Srv) init srvInit step srvStep invariant SrvInv

example := @kvsrv.events_reach

example : kvsrv.Safe := kvsrv.safe

#eval Mod.writeOne (mp_lib_src% kvsrv) ".lake/kvsrv-x64"

end Millipede.Tests.FormatKV
