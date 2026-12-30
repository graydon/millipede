module

public import Millipede.Examples.Gzip.Huffman
public import Millipede.Examples.Gzip.InflateFacts

/-!
# Inflate

A DEFLATE stream (RFC 1951) is a run of blocks, each a header of three bits followed by either
stored bytes or Huffman codes. A Huffman block's codes are literal bytes, the end of the block,
or a length and a distance, which copy `length` bytes from `distance` bytes back in the output.
The codes of a fixed block are the ones the RFC fixes, and a dynamic block's header gives the
lengths of its codes, themselves coded with a third Huffman code.

`inflate` decodes one part of a stream: a block's header, a stretch of a stored block, or one
code of a Huffman block. `Inflate` holds where the decoder is between calls: the mode, which says
what the next bits are, the bits read and not yet used, and the codes of the current block. A
caller decodes a stream of any size a buffer at a time by calling `inflate` in a loop of its own,
since it decides how the stream is framed and when its buffers are refilled and written out, as
`Millipede.Examples.Deflate.readMember` does for gzip. The cost of one call is bounded by the
longest header or copy, so the loop's cost is linear in its iterations.

The window holds the output, and a copy reads the bytes before its position, so the caller
writes out what `inflate` decodes and then moves the last 32768 bytes, as far as a distance
reaches, to the front. Every read and write is tested on the spot or follows from the room that
the precondition of `inflate` asks for, so the decoder is safe on every input, and a malformed
stream sets the mode to `modeError`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib

/-! ## The tables of RFC 1951 -/

/-- Each length code's least length, with its number of extra bits above bit 16. -/
mp table lengthCodes : Arr UInt64 29 :=
  Arr.ofFn fun i => (lengthBase.getD i 0 + lengthExtra.getD i 0 * 65536).toUInt64

/-- Each distance code's least distance, with its number of extra bits above bit 16. -/
mp table distCodes : Arr UInt64 30 :=
  Arr.ofFn fun i => (distBase.getD i 0 + distExtra.getD i 0 * 65536).toUInt64

/-- `codeLengthOrder` as a table. -/
mp table lengthOrder : Arr UInt64 19 := lengthOrderSpec

/-- `fixedLength` as a table, the literal and length code at 0 and the distance code at 288. -/
mp table fixedLengths : Arr UInt8 320 := fixedLengthsSpec

/-- `lengthCodes` holds `Spec.lengthBase` packed with `Spec.lengthExtra`. -/
public theorem lengthCodes_eq (i : Nat) (hi : i < 29) :
    (lengthCodes[i]'hi).toNat = Spec.lengthBase.getD i 0 + Spec.lengthExtra.getD i 0 * 65536 :=
  lengthCodesSpec_eq i hi

/-- `distCodes` holds `Spec.distBase` packed with `Spec.distExtra`. -/
public theorem distCodes_eq (i : Nat) (hi : i < 30) :
    (distCodes[i]'hi).toNat = Spec.distBase.getD i 0 + Spec.distExtra.getD i 0 * 65536 :=
  distCodesSpec_eq i hi

/-- `lengthOrder` matches `Spec.codeLengthOrder`. -/
public theorem lengthOrder_eq (i : Nat) (hi : i < 19) :
    (lengthOrder[i]'hi).toNat = Spec.codeLengthOrder.getD i 0 :=
  lengthOrderSpec_eq i hi

/-- The first 288 entries of `fixedLengths` represent `Spec.fixedLit`. -/
public theorem lensOf_fixedLengths_lit : lensOf fixedLengths 0 288 = Spec.fixedLit :=
  lensOf_fixedLengthsSpec_lit

/-- The 30 entries of `fixedLengths` from index `288` represent `List.replicate 30 5`. -/
public theorem lensOf_fixedLengths_dist : lensOf fixedLengths 288 30 = List.replicate 30 5 :=
  lensOf_fixedLengthsSpec_dist

-- Fill `count` entries of `lens` starting at `start` with `val`.
set_option mp.autoProve false in
mp def fillRepeat (lens : &mut (Arr UInt8 320)) (start count : usize) (val : UInt8) requires
  start + count ≤ 320 ∧ count ≤ 138 ensures FillRepeatPost lens lens' start count val.toUInt8 :
  Unit := do
  for j in 0...<min count 138
      invariant pref _ => FillRepeatPost lens lens' start (min pref.length count) val do
    lens[start + j] := val

mp prove fillRepeat by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [fillRepeat.Pre, fillRepeat.Post, FillRepeatPost, Scalar.toNat_usize,
      Scalar.bound_usize, sizeMax, Millipede.length_range_usize, List.length_nil,
      List.length_append, List.length_singleton, decide_eq_true_eq, Nat.toUInt8, UInt8.ofNat_toNat,
      Nat.zero_min] at *
  all_goals try mp_case obligation => omega
  · refine ⟨fun _ _ _ => trivial, fun _ _ _ _ => by omega⟩
  · have hmin1 : min 138 count = count := by omega
    have hmin2 : min pref.length count = count := by omega
    simp only [hmin1, hmin2] at hinv ⊢
    exact hinv
  · obtain ⟨h_out, h_in⟩ := hinv
    rcases hsp with ⟨rfl, _⟩
    have hmin1 : min (pref.length + 1) count = pref.length + 1 := by omega
    have hmin2 : min pref.length count = pref.length := by omega
    simp only [hmin1, hmin2] at h_out h_in ⊢
    refine ⟨fun i hi h => ?_, fun i hi h1 h2 => ?_⟩
    · rw [Vector.getElem_set_ne]
      · exact h_out i hi (by omega)
      · omega
    · by_cases heq : i = start + pref.length
      · subst heq
        simp [Vector.getElem_set_self]
      · rw [Vector.getElem_set_ne]
        · exact h_in i hi h1 (by omega)
        · omega
  · simp only [show min 138 count = count by omega] at hinv
    exact hinv

set_option mp.autoProve false in
mp def repPrev (lens : &(Arr UInt8 320)) (i : usize) (sym : UInt64) requires
  i ≤ 320 ∧ (sym = 16 → 0 < i) ensures
  result = if sym = 16 then (lens.toList.getD (i - 1) 0).toNat else 0 : UInt8 := do
  if sym == 16 then
    return lens[i - 1]
  return 0

mp prove repPrev by
  mp_vcgen
  all_goals
    try
      simp only [repPrev.Pre, repPrev.Post, decide_eq_true_eq, u64_beq_iff, UInt64.reduceToNat,
        Scalar.toNat, id_eq] at *
  all_goals
    try (
        have _h0 := h_pre.2.1 h_then
        have _hle := h_pre.1
        omega)
  · have _h0 := h_pre.2.1 h_then
    have _hle := h_pre.1
    simp only [h_then, ↓reduceIte]
    rw [arr320_getD (by omega)]
  · simp only [h_else, ↓reduceIte, UInt8.toNat_zero]

set_option mp.autoProve false in
mp def repBad (sym : UInt64) (i : usize) ensures result = true ↔ sym = 16 ∧ i = 0 : Bool := do
  if sym == 16 then
    return i == 0
  return false

mp prove repBad by
  mp_vcgen
  all_goals
    simp only [repBad.Pre, repBad.Post, decide_eq_true_eq, beq_iff_eq, u64_beq_iff,
      UInt64.reduceToNat] at *
  · simp [h_then]
  · simp [h_else]

-- The lengths of a dynamic block's codes, coded with the code-length code in `k.dist`, into
-- `k.lens`; gives false when they are malformed. Each iteration writes at least one length.
set_option mp.autoProve false in
mp def readLengths (c : &mut Reader UInt8) (b : &mut BitBuf) (k : &mut Codes)
  (total : usize) requires total ≤ 320 ensures ReadLengthsPost c_data c b k total result c' b' k' :
  Bool := do
  let mut i : usize := 0
  for _ in 0...<min total 320
      invariant pref _ => ReadLengthsInv c_data c b k total pref.length i' c' b' k' result do
    if i >= total then
      break
    let sym := decode (&mut c) (&mut b) (&k.dist)
    if !b.ok || sym > 18 then
      return false
    if sym < 16 then
      k.lens[i] := sym.toUInt8
      i := i + 1
    else
      if repBad sym i then
        return false
      let val := repPrev (&k.lens) i sym
      let d := sym -% 16
      let q := d >>> 1
      -- 16 -> (2, 3), 17 -> (3, 3), 18 -> (7, 11)
      let nbits := 2 +% d +% 3 *% q
      let rbase := 3 +% 8 *% q
      let rep := (rbase +% BitBuf.take (&mut c) (&mut b) nbits).toUsize
      if i + rep > total then
        return false
      fillRepeat (&mut k.lens) i rep val
      i := i + rep
  return b.ok

mp prove readLengths by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try
      first
      | exact True.intro
      | exact absurd True.intro ‹¬True›
      | exact slice_start_self _
      | exact False.elim (Bool.false_ne_true ‹_›)
      | ( unfold BitBuf.take.Pre
          exact True.intro)
      | ( refine (?_ : (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
          first
          | exact window_list_bounds_ite w ‹_› c.inside.2.2.1
          | exact window_list_bounds_ite ‹Window c.lo c.hi› ‹_› c.inside.2.2.1
          | exact window_pack_bounds_ite _ ‹_›
          | exact window_repack_bounds ‹_›)
  all_goals
    try (
        fail_if_success
          (first
            | unfold readLengths.Post
            | (change ReadLengthsInv _ _ _ _ _ _ _ _ _ _ _))
        try clear h_decode h_repPrev h_fillRepeat
        try
          simp only [BitBuf.take.Post] at h_take
          have _htk1 := h_take.1
          clear h_take
        try have hres := hinv.1 (fun h => by cases h)
        try subst hres
        try have _hi_le := readLengths_i_le hinv.2
        try clear hinv
        try simp only [repBad.Post] at h_repBad
        simp only [readLengths.Pre, repBad.Pre, repPrev.Pre, fillRepeat.Pre, BitBuf.take.Pre,
          Slice.toList_toVector, decide_eq_true_eq, not_eq_true_iff, and_self, ↓reduceIte,
          Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, UInt64.lt_iff_toNat_lt,
          UInt64.reduceToNat, sizeMax] at *
        first
        | exact True.intro
        | exact absurd True.intro ‹¬True›
        | exact False.elim (Bool.false_ne_true ‹_›)
        | ( rw [u64_repeatBits]
            · exact Nat.le_trans repeatBits_le (by decide)
            · omega
            · omega)
        | ( refine (?_ : _ ≤ 320 ∧ (_ = 16 → 0 < _) ∧ _)
            refine ⟨by omega, fun h16 => ?_, by omega⟩
            by_cases hz : i' = 0
            · exact absurd (h_repBad.mpr ⟨h16, hz⟩) ‹_›
            · omega)
        | ( have hci := c.inside
            try simp only [sizeMax] at hci
            omega))
  mp_case pre.Millipede.Examples.Deflate.fillRepeat.else.else.else.else.else.else.else
    obligation.loop_step.else.else.else.else.else.else =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    have _htk1 := h_take.1
    have _hi_le := readLengths_i_le hinv.2
    simp only [readLengths.Pre, fillRepeat.Pre, decide_eq_true_eq, not_eq_true_iff,
      Scalar.toNat_usize, Scalar.bound_usize, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
      sizeMax] at *
    rw [u64_repeatBits] at _htk1
    · have _hsum := u64_repeatSum _htk1 (by omega) (by omega)
      have _hle := repeatSum_le _htk1
      simp only [_hsum] at *
      omega
    · omega
    · omega
  mp_case loop_entry loop_step loop_exit =>
    try
      simp only [readLengths.Pre, repBad.Post, repPrev.Post, BitBuf.take.Post,
        Slice.toList_toVector, Millipede.length_range_usize, List.length_append,
        List.length_singleton, decide_eq_true_eq, ne_false_iff, not_eq_true_iff, and_self,
        ↓reduceIte, Scalar.toNat_usize, Scalar.toNat_u64, UInt64.lt_iff_toNat_lt,
        UInt64.reduceToNat] at *
  all_goals
    try
      first
      | exact absurd True.intro ‹¬True›
      | exact False.elim (Bool.false_ne_true ‹_›)
  case loop_entry => refine ⟨fun _ => trivial, readLengths_base⟩
  case loop_exit =>
    rw [readLengths.Post]
    exact
      readLengths_exit_some
        (by
          subst ‹result = some _›
          exact hinv.2)
  case loop_exit =>
    rw [readLengths.Post]
    exact
      readLengths_exit_none h_pre.1
        (by
          subst ‹result = none›
          exact hinv.2)
  case loop_step.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    rcases hsp with ⟨rfl, _⟩
    exact ⟨fun _ => trivial, readLengths_break hinv.2 (Or.inr ‹_›)⟩
  case loop_step.else.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    exact ⟨fun _ => trivial, readLengths_break hinv.2 (Or.inl ‹_›)⟩
  case loop_step.else.else.then.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    have hi_lt : i' < total := by omega
    exact
      ⟨fun h => absurd trivial h,
        readLengths_step_decErr hinv.2
          ⟨hi_lt, fun cl hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode cl hm)⟩ (Or.inl ‹_›)⟩
  case loop_step.else.else.else.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    have hi_lt : i' < total := by omega
    exact
      ⟨fun h => absurd trivial h,
        readLengths_step_decErr hinv.2
          ⟨hi_lt, fun cl hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode cl hm)⟩ (Or.inr ‹_›)⟩
  case loop_step.else.else.else.else.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    have hi_lt : i' < total := by omega
    exact
      ⟨fun _ => trivial,
        readLengths_step_lit hinv.2
          ⟨hi_lt, fun cl hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode cl hm)⟩
          ⟨h_pre.1, ‹_›, ‹_›, by
            rw [UInt64.toNat_toUInt8]
            exact Nat.mod_eq_of_lt (by omega)⟩⟩
  case loop_step.else.else.else.else.else.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    have ⟨h16, hi0⟩ := h_repBad.mp ‹_›
    have hi_lt : i' < total := by omega
    exact
      ⟨fun h => absurd trivial h,
        readLengths_step_zeroErr hinv.2
          ⟨hi_lt, fun cl hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode cl hm)⟩ ⟨‹_›, h16, hi0⟩⟩
  case loop_step.else.else.else.else.else.else.then =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    rw [u64_repeatBits] at h_take
    · have hro := repeatedAt_of_took h_take.1 (tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2)
      have hrs := u64_repeatSum h_take.1 (by omega) (by omega)
      simp only [hrs] at *
      have hi_lt : i' < total := by omega
      exact
        ⟨fun h => absurd trivial h,
          readLengths_step_repErr hinv.2
            ⟨h_pre.1, hi_lt, fun cl hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode cl hm), ‹_›, by
              omega, by omega, fun h16 => by
              by_cases hi0 : i' = 0
              · exact absurd (h_repBad.mpr ⟨h16, hi0⟩) ‹_›
              · omega⟩
            hro ‹_›⟩
    · omega
    · omega
  case loop_step.else.else.else.else.else.else.else =>
    have hres := hinv.1 (fun h => by cases h)
    subst hres
    rw [u64_repeatBits] at h_take
    · have hro := repeatedAt_of_took h_take.1 (tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2)
      have hrs := u64_repeatSum h_take.1 (by omega) (by omega)
      simp only [hrs] at *
      have hi_lt : i' < total := by omega
      exact
        ⟨fun _ => trivial,
          readLengths_step_repOk hinv.2
            ⟨h_pre.1, hi_lt, fun cl hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode cl hm), ‹_›, by
              omega, by omega, fun h16 => by
              by_cases hi0 : i' = 0
              · exact absurd (h_repBad.mpr ⟨h16, hi0⟩) ‹_›
              · omega⟩
            hro
            ⟨by omega, by
              rw [h_repPrev]
              split
              · rename_i h16
                have hi0 : 0 < i' := by
                  by_cases hz : i' = 0
                  · exact absurd (h_repBad.mpr ⟨h16, hz⟩) ‹_›
                  · omega
                rw [arr320_getD (by omega), Nat.toUInt8, UInt8.ofNat_toNat]
                try simp [h16]
              · rename_i h16
                try simp [h16],
              h_fillRepeat⟩⟩
    · omega
    · omega

-- The code-length code of a dynamic header into `k.dist`: the lengths of its first `count`
-- symbols in the order of `lengthOrder`, three bits each.
set_option mp.autoProve false in
mp def lengthCode (c : &mut Reader UInt8) (b : &mut BitBuf) (k : &mut Codes)
  (count : usize) requires count ≤ 19 ensures LengthCodePost c_data c b k count result c' b' k' :
  Bool := do
  for j in 0...<19
      invariant pref _ =>
      k'.lenTab = k.lenTab ∧
        k'.distTab = k.distTab ∧
        k'.dist = k.dist ∧ k'.lit = k.lit ∧ ZeroPrefix k'.lens pref.length do
    k.lens[j] := 0
  let order := lengthOrder.make ()
  for i in 0...<min count 19
      invariant pref _ => LengthCodeInv c_data c b k count pref.length c' b' k' do
    k.lens[(order[i] % 19).toUsize] := (BitBuf.take (&mut c) (&mut b) 3).toUInt8
  fromLengths (&mut k.dist) (&k.lens) 0 19

mp prove lengthCode by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try
      first
      | exact True.intro
      | exact absurd True.intro ‹¬True›
      | ( unfold BitBuf.take.Pre
          exact True.intro)
      | ( refine (?_ : (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
          first
          | exact window_pack_bounds_ite _ ‹_›
          | exact window_repack_bounds ‹_›)
  all_goals
    try (
        fail_if_success
          (first
            | unfold lengthCode.Post
            | unfold LengthCodeInv
            | unfold ZeroPrefix)
        try clear h_fromLengths h_make
        try have htk1 := (‹BitBuf.take.Post _ _ _ _ _ _ _›).1
        try
          simp only [lengthCode.Pre, fromLengths.Pre, BitBuf.take.Pre, Slice.toList_toVector,
            decide_eq_true_eq, and_self, ↓reduceIte, Scalar.toNat_u64, UInt64.reduceToNat,
            sizeMax] at *
        first
        | exact True.intro
        | exact absurd True.intro ‹¬True›
        | ( have hci := c.inside
            simp only [sizeMax] at hci
            omega)
        | ( exfalso
            try simp only [UInt64.toNat_mod, UInt64.reduceToNat] at *
            omega))
  case loop_entry.j =>
    exact
      ⟨rfl, rfl, rfl, rfl, fun idx _ hlt => by
        simp only [List.length_nil] at hlt
        exact absurd hlt (Nat.not_lt_zero _)⟩
  case loop_step.j =>
    rcases hsp with ⟨rfl, _⟩
    obtain ⟨hlt0, hdt0, hdst0, hl0, hz⟩ := hinv
    refine ⟨hlt0, hdt0, hdst0, hl0, fun idx hi hlt => ?_⟩
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases heq : idx = pref.length
    · subst heq
      simp [Vector.getElem_set_self]
    · rw [Vector.getElem_set_ne]
      · exact hz idx hi (by omega)
      · omega
  mp_case loop_entry.i loop_step.i loop_exit.i =>
    try
      simp only [lengthCode.Pre, lengthCode.Post, lengthOrder.make.Post, BitBuf.take.Post,
        fromLengths.Post, Slice.toList_toVector, Millipede.length_range_usize, List.length_nil,
        List.length_append, List.length_singleton, decide_eq_true_eq, and_self, ↓reduceIte,
        Scalar.toNat_u64, UInt64.reduceToNat] at *
  case loop_entry.i =>
    obtain ⟨_, _, _, _, hz⟩ := hinv
    rw [LengthCodeInv]
    simp only [Window.start_hi, Nat.zero_min]
    refine
      ⟨trivial, fun h => h, fun h => h, fun _ h => h, trivial, trivial, trivial, trivial,
        fun _ hok => ?_⟩
    refine ⟨fun r hr => ?_, fun hnone => ?_⟩
    · simp only [Spec.readList, Option.some.injEq] at hr
      cases hr
      have hzero :=
        lensOf_all_zero (lens := k'.lens) (start := 0) (len := 19)
          (by
            intro idx hi hs
            simpa [Nat.zero_add] using hz idx (by omega) (by omega))
      simp only [Nat.min_eq_left (by omega : 19 ≤ 288)] at hzero
      rw [hzero, codeLengthLengths_nil]
      exact ⟨hok, rfl, rfl⟩
    · simp [Spec.readList] at hnone
  case loop_step.i.then =>
    rcases hsp with ⟨rfl, _⟩
    have hinv_lc : LengthCodeInv _ _ _ _ _ _ _ _ _ := ‹_›
    rw [LengthCodeInv] at hinv_lc ⊢
    try
      simp only [show min 19 count = count by omega,
        show min pref.length count = count by omega] at hinv_lc ⊢
    exact hinv_lc
  case loop_step.i.else =>
    rcases hsp with ⟨rfl, _⟩
    subst h_make
    have hinv_lc : LengthCodeInv _ _ _ _ _ _ _ _ _ := ‹_›
    rw [LengthCodeInv] at hinv_lc ⊢
    try
      simp only [show min (pref.length + 1) count = pref.length + 1 by omega,
        show min pref.length count = pref.length by omega] at hinv_lc ⊢
    have hlt_ord := codeLengthOrder_lt pref.length (by omega)
    have hord_eq := lengthOrder_eq pref.length (by omega)
    have hidx_eq :
      ((lengthOrder[pref.length]'(by omega) % 19).toNat) =
        Spec.codeLengthOrder.getD pref.length 0 := by
      rw [UInt64.toNat_mod, hord_eq]
      exact Nat.mod_eq_of_lt hlt_ord
    obtain ⟨hlt, htook⟩ := h_take
    have htk := tookAt_of (.of ‹_› ‹_› ‹_›) htook
    obtain ⟨hci, hbwf, hbokm, hbokf, hltab, hdtab, hlit, hdist, hspec⟩ := hinv_lc
    refine
      ⟨htk.hi.trans hci, fun hwf => htk.wf (hbwf hwf), fun h => hbokm (htk.okMono h),
        (fun hwf h => htk.ok_false (hbokf hwf h)), hltab, hdtab, hlit, hdist, fun hwf hok => ?_⟩
    refine ⟨fun r hr => ?_, fun hnone => ?_⟩
    · rw [readList_add 3 pref.length 1] at hr
      rcases hrl :
        Spec.readList 3 pref.length
          (BitBuf.stream (List.take (c.hi - c.lo) (List.drop c.lo c_data.toList)) b) with
        _ | r0
      · simp [hrl] at hr
      · obtain ⟨hb'ok, hcl, hrest⟩ := (hspec hwf hok).1 r0 hrl
        have hr0len := (readList_length 3 pref.length _ hrl).1
        rw [hrl, Option.bind_eq_bind, Option.bind_some] at hr
        rcases
          Nat.lt_or_ge
            (BitBuf.stream (List.take (c'.hi - c'.lo) (List.drop c'.lo c_data.toList)) b').length
            3 with
          hlt3 | hle3
        · have hlt3' : r0.rest.length < 3 := by
            rw [← hrest]
            exact hlt3
          simp only [readList_one, (readBits_eq_none_iff 3 r0.rest).mpr hlt3', Option.map_none,
            Option.bind_none] at hr
          cases hr
        · have hrb :=
            htk.readBits (hbwf hwf) hlt
              (by
                simp only [BitPos.stream, BitPos.of, Window.rest]
                exact hle3)
          have hok2 :=
            htk.takeOk_ok (hbwf hwf)
              (by
                simp only [BitPos.stream, BitPos.of, Window.rest]
                exact hle3)
          simp only [BitPos.stream, BitPos.of, Window.rest] at hrb hok2
          rw [← hrest, readList_one, hrb] at hr
          simp only [Option.map_some, Option.bind_some, Option.some.injEq] at hr
          cases hr
          refine ⟨by rw [hok2, hb'ok], ?_, rfl⟩
          have h19 : min 19 288 = 19 := Nat.min_eq_left (by omega)
          simp only [hidx_eq]
          rw [show
              ∀ (v : UInt8) p,
                Vector.set k'.lens (Spec.codeLengthOrder.getD pref.length 0) v p =
                  k'.lens.set (0 + Spec.codeLengthOrder.getD pref.length 0) v (by omega)
              from fun _ _ => by simp only [Nat.zero_add]]
          rw [lensOf_set_inside (lens := k'.lens) (start := 0) (len := 19) (k :=
              Spec.codeLengthOrder.getD pref.length 0) (by omega)
              (by
                rw [h19]
                exact hlt_ord)
              (by
                simp [UInt64.toNat_toUInt8]
                omega)]
          simp only [UInt64.toNat_toUInt8, Nat.mod_eq_of_lt (by omega : _ < 256)]
          rw [hcl,
            codeLengthLengths_append r0.value _
              (by
                rw [hr0len]
                omega),
            hr0len]
    · rw [readList_add 3 pref.length 1] at hnone
      rcases hrl :
        Spec.readList 3 pref.length
          (BitBuf.stream (List.take (c.hi - c.lo) (List.drop c.lo c_data.toList)) b) with
        _ | r0
      · have hshort := (hspec hwf hok).2 hrl
        exact htk.ok_false hshort
      · obtain ⟨_, _, hrest⟩ := (hspec hwf hok).1 r0 hrl
        rw [hrl, Option.bind_eq_bind, Option.bind_some, readList_one] at hnone
        cases hrb : Spec.readBits 3 r0.rest with
        | none =>
          rw [readBits_eq_none_iff, ← hrest] at hrb
          exact
            htk.takeShort_ok (hbwf hwf)
              (by
                simp only [BitPos.stream, BitPos.of, Window.rest]
                exact hrb)
        | some t => simp [hrb] at hnone
  case
    loop_exit.i =>
    have hpre0 : _ ∧ _ ∧ _ ∧ _ ∧ ZeroPrefix _ _ :=
      ‹_ = k.lenTab ∧ _ = k.distTab ∧ _ = k.dist ∧ _ = k.lit ∧ ZeroPrefix _ _›
    obtain ⟨hp_lt, hp_dt, hp_rest⟩ := hpre0
    obtain ⟨_, hp_lit, _⟩ := hp_rest
    rw [LengthCodeInv] at hinv
    rw [LengthCodePost]
    simp only [show min 19 count = count by omega, Window.rest] at hinv ⊢
    obtain ⟨hci, hbwf, hbokm, hbokf, hltab, hdtab, hlit, -, hspec⟩ := hinv
    obtain ⟨hfit, hmod⟩ := h_fromLengths
    refine
      ⟨hci, hbwf, hbokm, hbokf, hltab.trans hp_lt, hdtab.trans hp_dt, hlit.trans hp_lit, fun hres =>
        hmod hres, fun hwf hok => ?_⟩
    refine ⟨fun r hr => ?_, fun hnone => (hspec hwf hok).2 hnone⟩
    obtain ⟨hb'ok, hlens, hrest⟩ := (hspec hwf hok).1 r hr
    refine ⟨hb'ok, hlens, hrest, ?_⟩
    rw [← hlens]
    exact hfit

-- The header of a dynamic block after its first three bits: the numbers of codes, the
-- code-length code, and the lengths of the literal and length code and of the distance code.
set_option mp.autoProve false in
mp def dynamicCodes (c : &mut Reader UInt8) (b : &mut BitBuf) (k : &mut Codes) ensures
  DynamicCodesPost c_data c b k result c' b' k' : Bool := do
  let nlen := BitBuf.take (&mut c) (&mut b) 5 +% 257
  let ndist := BitBuf.take (&mut c) (&mut b) 5 +% 1
  let ncode := BitBuf.take (&mut c) (&mut b) 4 +% 4
  if nlen > 286 || ndist > 30 then
    return false
  if !lengthCode (&mut c) (&mut b) (&mut k) ncode.toUsize then
    return false
  let n := nlen.toUsize
  if !readLengths (&mut c) (&mut b) (&mut k) (n + ndist.toUsize) then
    return false
  if k.lens[256] == 0 then
    return false
  if !fromLengths (&mut k.lit) (&k.lens) 0 n then
    return false
  fromLengths (&mut k.dist) (&k.lens) n ndist.toUsize

mp prove dynamicCodes by
  mp_vcgen
  all_goals
    try (
        fail_if_success unfold dynamicCodes.Post
        first
        | exact True.intro
        | exact absurd True.intro ‹¬True›
        | ( unfold BitBuf.take.Pre
            exact True.intro)
        | ( refine (?_ : (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
            first
            | exact window_pack_bounds_ite _ ‹_›
            | exact window_slice_inside_ite _ ‹_›
            | exact window_repack_bounds ‹_›
            | exact took_window_inside h_take.2 ‹_›)
        | ( try clear h_lengthCode h_readLengths h_fromLengths h_fromLengths_2
            try
              simp only [BitBuf.take.Post] at h_take
              have ht1 := h_take.1
              clear h_take
            try
              simp only [BitBuf.take.Post] at h_take_2
              have ht2 := h_take_2.1
              clear h_take_2
            try
              simp only [BitBuf.take.Post] at h_take_3
              have ht3 := h_take_3.1
              clear h_take_3
            try
              simp only [dynamicCodes.Pre, BitBuf.take.Pre, lengthCode.Pre, readLengths.Pre,
                fromLengths.Pre, Slice.toList_toVector, decide_eq_true_eq, ne_false_iff,
                not_eq_true_iff, beq_iff_eq, and_self, ↓reduceIte, Scalar.toNat_usize,
                Scalar.bound_usize, UInt64.toNat_add, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat,
                sizeMax] at *
            try rw [u64_add_257 ht1] at *
            try rw [u64_add_1 ht2] at *
            try rw [u64_add_4 ht3] at *
            first
            | exact True.intro
            | exact absurd True.intro ‹¬True›
            | ( have hci := c.inside
                simp only [sizeMax] at hci
                omega)))
  mp_case post =>
    dsimp only [dynamicCodes.Post]
    try
      simp only [dynamicCodes.Pre, BitBuf.take.Post, lengthCode.Post, readLengths.Post,
        Slice.toList_toVector, decide_eq_true_eq, not_eq_true_iff, ne_false_iff, beq_iff_eq,
        and_self, ↓reduceIte, Scalar.toNat_usize, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
        UInt64.reduceToNat] at *
    try rw [u64_add_257 h_take.1] at *
    try rw [u64_add_1 h_take_2.1] at *
    try rw [u64_add_4 h_take_3.1] at *
  case post.then.then |
    post.else.then =>
    have ht1 := tookAt_of (d := c_data) (.of (c := c) ‹_› ‹_› ‹_›) h_take.2
    have ht2 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_2.2
    have ht3 := tookAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_take_3.2
    dsimp only [PosSpan.of] at ht1 ht2 ht3
    refine dynamicCodes_fail_bounds ⟨ht1, h_take.1, ht2, h_take_2.1, ht3, h_take_3.1⟩ ?_
    first
    | exact Or.inl ‹_›
    | exact Or.inr ‹_›
  case
    post.else.else.then =>
    have ht1 := tookAt_of (d := c_data) (.of (c := c) ‹_› ‹_› ‹_›) h_take.2
    have ht2 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_2.2
    have ht3 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_3.2
    have hlc := lengthCodeAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_lengthCode
    dsimp only [PosSpan.of] at ht1 ht2 ht3 hlc
    simp only [h_then] at hlc
    exact dynamicCodes_fail_lc ⟨ht1, h_take.1, ht2, h_take_2.1, ht3, h_take_3.1⟩ hlc
  case
    post.else.else.else.then =>
    have ht1 := tookAt_of (d := c_data) (.of (c := c) ‹_› ‹_› ‹_›) h_take.2
    have ht2 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_2.2
    have ht3 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_3.2
    have hlc := lengthCodeAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_lengthCode
    have hrl := readLengthsAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_readLengths
    dsimp only [PosSpan.of] at ht1 ht2 ht3 hlc hrl
    simp only [h_else_3] at hlc
    simp only [h_then] at hrl
    exact dynamicCodes_fail_rl ⟨ht1, h_take.1, ht2, h_take_2.1, ht3, h_take_3.1⟩ hlc hrl
  case
    post.else.else.else.else.then =>
    have ht1 := tookAt_of (d := c_data) (.of (c := c) ‹_› ‹_› ‹_›) h_take.2
    have ht2 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_2.2
    have ht3 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_3.2
    have hlc := lengthCodeAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_lengthCode
    have hrl := readLengthsAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_readLengths
    dsimp only [PosSpan.of] at ht1 ht2 ht3 hlc hrl
    simp only [h_else_3] at hlc
    simp only [h_else_4] at hrl
    exact
      dynamicCodes_fail_eob ⟨ht1, h_take.1, ht2, h_take_2.1, ht3, h_take_3.1⟩
        ⟨by omega, by omega, hlc, hrl⟩ (by simpa [decide_eq_true_eq, beq_iff_eq] using h_then)
  case
    post.else.else.else.else.else.then =>
    have ht1 := tookAt_of (d := c_data) (.of (c := c) ‹_› ‹_› ‹_›) h_take.2
    have ht2 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_2.2
    have ht3 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_3.2
    have hlc := lengthCodeAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_lengthCode
    have hrl := readLengthsAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_readLengths
    dsimp only [PosSpan.of] at ht1 ht2 ht3 hlc hrl
    simp only [h_else_3] at hlc
    simp only [h_else_4] at hrl
    simp only [h_then] at h_fromLengths
    exact
      dynamicCodes_fail_lit ⟨ht1, h_take.1, ht2, h_take_2.1, ht3, h_take_3.1⟩
        ⟨by omega, by omega, hlc, hrl⟩ h_fromLengths
  case
    post.else.else.else.else.else.else =>
    have ht1 := tookAt_of (d := c_data) (.of (c := c) ‹_› ‹_› ‹_›) h_take.2
    have ht2 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_2.2
    have ht3 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take_3.2
    have hlc := lengthCodeAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_lengthCode
    have hrl := readLengthsAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_readLengths
    dsimp only [PosSpan.of] at ht1 ht2 ht3 hlc hrl
    simp only [h_else_3] at hlc
    simp only [h_else_4] at hrl
    simp only [h_else_6] at h_fromLengths
    exact
      dynamicCodes_fin ⟨ht1, h_take.1, ht2, h_take_2.1, ht3, h_take_3.1⟩
        ⟨by omega, by omega, hlc, hrl⟩ ⟨‹_›, h_fromLengths, h_fromLengths_2⟩
  all_goals
    try
      first
      | exact True.intro
      | exact absurd True.intro ‹¬True›

set_option mp.autoProve false in
mp def header (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &mut Codes) ensures
  HeaderPost c_data c b k c' b' blk' k' : Unit := do
  let last := BitBuf.take (&mut c) (&mut b) 1
  let kind := BitBuf.take (&mut c) (&mut b) 2
  blk.last := last == 1
  if kind == 0 then
    BitBuf.align (&mut b)
    let len := BitBuf.take (&mut c) (&mut b) 16
    let check := BitBuf.take (&mut c) (&mut b) 16
    blk.left := len
    if len ^^^ check == 65535 then
      blk.mode := modeStored
    else
      blk.mode := modeError
  else if kind == 1 then
    k.lens := fixedLengths.make ()
    let _ := fromLengths (&mut k.lit) (&k.lens) 0 288
    let _ := fromLengths (&mut k.dist) (&k.lens) 288 30
    blk.mode := modeCodes
  else if kind == 2 then
    if dynamicCodes (&mut c) (&mut b) (&mut k) then
      blk.mode := modeCodes
    else
      blk.mode := modeError
  else
    blk.mode := modeError

mp prove header by
  mp_vcgen
  all_goals
    try
      first
      | exact True.intro
      | exact absurd True.intro ‹¬True›
      | ( unfold BitBuf.take.Pre
          exact True.intro)
      | ( refine (?_ : (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
          first
          | exact window_pack_bounds_ite _ ‹_›
          | exact window_slice_inside_ite _ ‹_›
          | exact window_repack_bounds ‹_›
          | exact took_window_inside h_take.2 ‹_›)
  mp_case post =>
    try dsimp only [header.Post]
    try
      simp only [Slice.toList_toVector, decide_eq_true_eq, u64_beq_iff, u64_xor_toNat, and_self,
        ↓reduceIte, UInt64.reduceToNat] at *
  case post.then.then |
    post.then.else =>
    try dsimp only [BitBuf.align.Post] at h_align
    exact
      header_stored
        ⟨tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2, h_take.1, tookAt_of (.of ‹_› ‹_› ‹_›) h_take_2.2,
          h_take_2.1, h_then⟩
        ⟨‹_›, tookAt_of (.of ‹_› ‹_› ‹_›) h_take_3.2, h_take_3.1,
          tookAt_of (.of ‹_› ‹_› ‹_›) h_take_4.2, h_take_4.1⟩
        ⟨rfl, rfl, rfl, by simp_all [modeStored, modeError]⟩
  case post.else.then =>
    try dsimp only [fixedLengths.make.Post] at h_make
    subst ‹_ = fixedLengths›
    obtain ⟨hlit_iff, hlit_m⟩ := h_fromLengths
    obtain ⟨hdist_iff, hdist_m⟩ := h_fromLengths_2
    have hmlit := hlit_m (hlit_iff.mpr (by rw [lensOf_fixedLengths_lit, fits_fixedLit]))
    rw [lensOf_fixedLengths_lit] at hmlit
    have hmdist := hdist_m (hdist_iff.mpr (by rw [lensOf_fixedLengths_dist, fits_fixedDist30]))
    rw [lensOf_fixedLengths_dist] at hmdist
    exact
      header_fixed
        ⟨tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2, h_take.1, tookAt_of (.of ‹_› ‹_› ‹_›) h_take_2.2,
          h_take_2.1⟩
        ⟨h_then, rfl, hmlit, hmdist, rfl, rfl, rfl, rfl⟩
  case post.else.else.then.then | post.else.else.then.else =>
    exact
      header_dynamic
        ⟨tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2, h_take.1, tookAt_of (.of ‹_› ‹_› ‹_›) h_take_2.2,
          h_take_2.1⟩
        ⟨h_then, dynamicCodesPost_of (.of ‹_› ‹_› ‹_›) h_dynamicCodes, rfl, by
          simp_all [modeCodes, modeError]⟩
  case post.else.else.else =>
    exact
      header_bad_kind
        ⟨tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2, h_take.1, tookAt_of (.of ‹_› ‹_› ‹_›) h_take_2.2,
          h_take_2.1⟩
        ⟨rfl, ‹_›, ‹_›, ‹_›, rfl⟩
  all_goals
    try clear h_dynamicCodes h_fromLengths h_fromLengths_2 h_make
    try clear h_take h_take_2 h_take_3 h_take_4 h_align
    try
      simp only [header.Pre, BitBuf.take.Pre, fromLengths.Pre, fixedLengths.make.Post,
        Slice.toList_toVector, decide_eq_true_eq, u64_beq_iff, and_self, ↓reduceIte,
        UInt64.reduceToNat, sizeMax] at *
    first
    | exact True.intro
    | exact absurd True.intro ‹¬True›
    | ( have hci := c.inside
        simp only [sizeMax] at hci
        omega)

/-! ## Block data -/

-- Copy `len` bytes from `out - back` in the window, one byte at a time so overlaps repeat.
set_option mp.autoProve false in
mp def copyBytes (win : &mut (Arr UInt8 98304)) (out len back : usize) requires
  out + len ≤ 98304 ∧ len ≤ 258 ∧ 0 < back ∧ back ≤ out ensures
  ∀ hist, WindowMatches hist out win → WindowMatches (Spec.copy back hist len) (out + len) win' :
  Unit := do
  for j in 0...<min len 258
      invariant pref _ =>
      ∀ hist,
        WindowMatches hist out win →
          WindowMatches (Spec.copy back hist (min pref.length len)) (out + min pref.length len)
            win' do
    win[out + j] := win[out + j - back]

mp prove copyBytes by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [copyBytes.Pre, copyBytes.Post, Scalar.toNat_usize, Scalar.bound_usize, sizeMax,
      Millipede.length_range_usize, List.length_nil, List.length_append, List.length_singleton,
      decide_eq_true_eq, Nat.zero_min, Spec.copy, Nat.add_zero] at *
  all_goals try mp_case obligation => omega
  · assumption
  · simp only [show min 258 len = len by omega, show min pref.length len = len by omega] at *
    exact hinv
  · rcases hsp with ⟨rfl, _⟩
    simp only [show min (pref.length + 1) len = pref.length + 1 by omega,
      show min pref.length len = pref.length by omega] at *
    intro hist hw
    have hw_j := hinv hist hw
    have hget := hw_j.get_back (back := back) ⟨by omega, by omega, by omega⟩
    have hpush := hw_j.push (by omega) (win'[out + pref.length - back]'(by omega))
    have hcopy :
      Spec.copy back hist (pref.length + 1) =
        Spec.copy back hist pref.length ++ [win'[out + pref.length - back]'(by omega)] := by
      rw [copy_succ_one back pref.length hist, hget]
    rw [← hcopy, Nat.add_assoc] at hpush
    exact hpush
  · simp only [show min 258 len = len by omega] at hinv
    exact hinv

-- Copy `n` bytes directly from `c` into `win[out ..< out + n]`.
set_option mp.autoProve false in
mp def copyFromCursor (c : &mut Reader UInt8) (win : &mut (Arr UInt8 98304))
  (out n : usize) requires out + n ≤ 98304 ∧ n ≤ c.hi - c.lo ensures
  c'.lo = c.lo ∧
    c'.hi = c.hi ∧
    (n ≤ 65536 →
      ∀ hist,
        WindowMatches hist out win →
          WindowMatches (hist ++ (Window.rest c_data c).take n) (out + n) win') :
  Unit := do
  for j in 0...<min n 65536
      invariant pref _ =>
      n ≤ 65536 →
        ∀ hist,
          WindowMatches hist out win →
            WindowMatches (hist ++ (Window.rest c_data c).take (min pref.length n))
              (out + min pref.length n) win' do
    win[out + j] := c[j]

mp prove copyFromCursor by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    simp only [copyFromCursor.Pre, copyFromCursor.Post, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax, Millipede.length_range_usize, List.length_nil, List.length_append,
      List.length_singleton, decide_eq_true_eq, Nat.zero_min, List.take_zero, List.append_nil,
      Nat.add_zero, Nat.zero_add, Slice.len, Window.start_lo, Window.start_hi, true_and] at *
  mp_case obligation =>
    have := c.inside
    omega
  · assumption
  · intro hn
    simp only [show min 65536 n = n by omega, show min pref.length n = n by omega] at *
    exact hinv hn
  · rcases hsp with ⟨rfl, _⟩
    intro hn hist hw
    simp only [show min (pref.length + 1) n = pref.length + 1 by omega,
      show min pref.length n = pref.length by omega] at *
    have hw_j := hinv hn hist hw
    have _ := c.inside
    have hdl : c_data.len = c_data.toList.length := rfl
    have hlt : pref.length < (Window.rest c_data c).length := by
      simp only [Window.rest, List.length_take, List.length_drop]
      omega
    have hbyte :
      c_data.toVector[c.lo + pref.length]'(by omega) = (Window.rest c_data c)[pref.length]'hlt := by
      simp [Slice.toVector, Window.rest]
    have hpush := hw_j.push (by omega) (c_data.toVector[c.lo + pref.length]'(by omega))
    have htake :
      (Window.rest c_data c).take (pref.length + 1) =
        (Window.rest c_data c).take pref.length ++
          [c_data.toVector[c.lo + pref.length]'(by omega)] := by
      rw [List.take_succ, List.getElem?_eq_getElem hlt, ← hbyte]
      simp
    simp only [Window.rest] at htake
    rw [List.append_assoc, ← htake, Nat.add_assoc] at hpush
    exact hpush
  · intro hn
    simp only [show min 65536 n = n by omega] at hinv
    exact hinv hn

set_option mp.autoProve false in
mp def copyOk (ok : Bool) (dist : UInt64) (out : usize) (len : UInt64) requires
  out ≤ sizeMax ensures (result ↔ ok = true ∧ 0 < dist ∧ dist ≤ out ∧ len ≤ 258) : Bool := do
  if !ok then
    return false
  if dist == 0 then
    return false
  if dist > out.toUInt64 then
    return false
  if len > 258 then
    return false
  return true

mp prove copyOk by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [copyOk.Pre, copyOk.Post, not_eq_true_iff, u64_beq_iff, decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.reduceToNat, sizeMax] at *
    have hmod : out < 2 ^ 64 := by omega
    try rw [Nat.mod_eq_of_lt hmod] at *
    try cases ok <;> simp_all <;> omega

-- One code of a Huffman block at `out`, where the window has room for the longest copy; gives the
-- position after what it writes.
set_option mp.autoProve false in
mp def code (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &Codes)
  (win : &mut (Arr UInt8 98304)) (out : usize) requires out + 258 ≤ 98304 ensures
  CodePost c_data c ⟨b, blk, win⟩ k out result c' ⟨b', blk', win'⟩ : usize := do
  let sym := decode (&mut c) (&mut b) (&k.lit)
  if sym < 256 then
    win[out] := sym.toUInt8
    return out + 1
  if sym == 256 then
    if blk.last then
      blk.mode := modeEnd
    else
      blk.mode := modeHeader
    return out
  if sym > 285 then
    blk.mode := modeError
    return out
  let lc := k.lenTab[(sym - 257).toUsize]
  let len := lc % 65536 +% BitBuf.take (&mut c) (&mut b) (lc / 65536 % 32)
  let dsym := decode (&mut c) (&mut b) (&k.dist)
  if dsym > 29 then
    blk.mode := modeError
    return out
  let dc := k.distTab[dsym.toUsize]
  let dist := dc % 65536 +% BitBuf.take (&mut c) (&mut b) (dc / 65536 % 32)
  if !copyOk b.ok dist out len then
    blk.mode := modeError
    return out
  copyBytes (&mut win) out len.toUsize dist.toUsize
  return out + len.toUsize

mp prove code by
  mp_vcgen
  all_goals try (
    fail_if_success unfold code.Post
    first
      | exact True.intro
      | exact absurd True.intro ‹¬True›
      | (unfold BitBuf.take.Pre
         exact True.intro)
      | exact slice_start_bounds _ c
      | (refine (?_ :
            (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
         first
           | exact window_pack_bounds_ite _ ‹_›
           | exact window_slice_inside_ite _ ‹_›
           | exact window_repack_bounds ‹_›
           | exact window_inside_step c _ (window_lo_hi_of_eq ‹_›)
           | exact window_inside_step c _ (window_lo_hi_of_sub _ ‹_›))
      | ((simp only [Window.start_lo, Window.start_hi, sizeMax]) <;>
           exact slice_start_bounds _ c)
      | (try clear h_decode h_decode_2 h_copyBytes
         try simp only [copyOk.Post] at h_copyOk
         try simp only [ne_false_iff, not_eq_true_iff] at h_else_5
         try obtain ⟨_, _, hdist_ok, hlen_ok⟩ := h_copyOk.mp h_else_5
         try clear h_take h_take_2 h_copyOk
         try simp only [code.Pre, BitBuf.take.Pre, copyOk.Pre,
           copyBytes.Pre, Window.start_lo, Window.start_hi,
           Slice.toList_toVector, decide_eq_true_eq, u64_beq_iff,
           u64_mod_65536, u64_div_65536_mod_32,
           and_self, ↓reduceIte, Scalar.toNat_usize, Scalar.bound_usize,
           Scalar.toNat_u64, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
           UInt64.toNat_ofNat, sizeMax] at *
         first
           | exact True.intro
           | exact absurd True.intro ‹¬True›
           | omega
           | (have hci := c.inside
              simp only [sizeMax] at hci
              omega)
           | (try rw [mod_pow64_lt (by omega : out < 2 ^ 64)] at *
              try rw [u64_sub_257 (by omega)] at *
              have hci := c.inside
              simp only [sizeMax] at hci
              omega)))
  mp_case post =>
    dsimp only [code.Post]
    try simp only [code.Pre, BitBuf.take.Post, copyOk.Post,
      Slice.toList_toVector, decide_eq_true_eq, u64_beq_iff, u64_mod_65536,
      u64_div_65536_mod_32, not_eq_true_iff, ne_false_iff, and_self,
      ↓reduceIte, Scalar.toNat_usize, Scalar.toNat_u64,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat] at *
  case post.then =>
    exact code_lit
      (fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode l hm)) ⟨‹_›, h_pre.1⟩
  case post.else.then.then | post.else.then.else =>
    exact code_eob
      (fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode l hm))
      ⟨‹_›, h_pre.1, rfl, by
        first
          | (rw [if_pos ‹_›]
             rfl)
          | (rw [if_neg ‹_›]
             rfl)⟩
  case post.else.else.then =>
    exact code_sym_bad
      (fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode l hm)) ⟨‹_›, h_pre.1, rfl⟩
  case post.else.else.else.then =>
    have hd1 : ∀ l, Models k.lit l →
        DecodedAt (BitPos.of c_data c b) (BitPos.of c_data _ _) l _ :=
      fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode l hm)
    have ht1 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take.2
    have hd2 : ∀ l, Models k.dist l →
        DecodedAt (BitPos.of c_data _ _) (BitPos.of c_data w _) l _ :=
      fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode_2 l hm)
    exact code_dsym_bad
      ⟨hd1, by omega, by omega, ht1, h_take.1,
       fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2, hd2, ‹_›⟩
      ⟨rfl, rfl, h_pre.1, rfl⟩
  case post.else.else.else.else.then =>
    have hd1 : ∀ l, Models k.lit l →
        DecodedAt (BitPos.of c_data c b) (BitPos.of c_data _ _) l _ :=
      fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode l hm)
    have ht1 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take.2
    have hd2 : ∀ l, Models k.dist l →
        DecodedAt (BitPos.of c_data _ _) (BitPos.of c_data _ _) l _ :=
      fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode_2 l hm)
    have ht2 := tookAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_take_2.2
    exact code_copy_fail
      ⟨hd1, by omega, by omega, fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1,
       fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2, ht1, h_take.1⟩
      ⟨hd2, by omega, fun hk => (distTab_parts hk (by omega)).1,
       fun hk => (distTab_parts hk (by omega)).2, ht2, h_take_2.1⟩
      ⟨rfl, rfl, h_pre.1, rfl, by simpa [h_then] using h_copyOk⟩
  case post.else.else.else.else.else =>
    obtain ⟨hok1, hok2, hok_rest⟩ := h_copyOk.mp h_else_5
    obtain ⟨hok3, hok4⟩ := hok_rest
    have hd1 : ∀ l, Models k.lit l →
        DecodedAt (BitPos.of c_data c b) (BitPos.of c_data _ _) l _ :=
      fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode l hm)
    have ht1 := tookAt_of (d := c_data) (.of ‹_› ‹_› ‹_›) h_take.2
    have hd2 : ∀ l, Models k.dist l →
        DecodedAt (BitPos.of c_data _ _) (BitPos.of c_data _ _) l _ :=
      fun l hm => decodedAt_of (.of ‹_› ‹_› ‹_›) (h_decode_2 l hm)
    have ht2 := tookAt_of (d := c_data) (.of (c' := w) ‹_› ‹_› ‹_›) h_take_2.2
    exact code_copy_ok
      ⟨hd1, by omega, by omega, fun hk => (lenTab_u64_parts hk (by omega) ‹_›).1,
       fun hk => (lenTab_u64_parts hk (by omega) ‹_›).2, ht1, h_take.1⟩
      ⟨hd2, by omega, fun hk => (distTab_parts hk (by omega)).1,
       fun hk => (distTab_parts hk (by omega)).2, ht2, h_take_2.1⟩
      ⟨rfl, rfl, hok1, hok2, hok3, hok4, h_pre.1, h_copyBytes⟩
  all_goals try first
    | exact True.intro
    | exact absurd True.intro ‹¬True›
      | (try rw [mod_pow64_lt (by omega : out < 2 ^ 64)] at *
         try rw [u64_sub_257 (by omega)] at *
         have hci := c.inside
         simp only [sizeMax] at hci
         omega)

-- A stretch of a stored block at `out`, up to `room` bytes; gives the position after it. A byte
set_option mp.autoProve false in
mp def storedLen (avail : usize) (left : UInt64) (room : usize) requires avail ≤ sizeMax ensures
  result = min (min avail left) room : usize := do
  let mut n := avail
  if left < n.toUInt64 then
    n := left.toUsize
  if room < n then
    n := room
  return n

mp prove storedLen by
  mp_vcgen
  all_goals try exact True.intro
  all_goals
    simp only [storedLen.Pre, storedLen.Post, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat', Nat.min_def, sizeMax] at *
    try rw [Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)] at *
  all_goals try split
  all_goals try split
  all_goals omega

-- -- One step of a stored block at `out`, writing at most `room` bytes: when the block has ended it
-- -- moves on, and otherwise it reads bytes straight from `c` after draining the bit buffer. What
-- the bit buffer holds is read from it, and the rest straight from the cursor.
set_option mp.autoProve false in
mp def stored (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block)
  (win : &mut (Arr UInt8 98304)) (out : usize) (room : usize) requires out + room ≤ 98304 ensures
  StoredPost c_data c ⟨b, blk, win⟩ out room result c' ⟨b', blk', win'⟩ : usize := do
  if blk.left == 0 then
    if blk.last then
      blk.mode := modeEnd
    else
      blk.mode := modeHeader
    return out
  if room == 0 then
    return out
  if b.count >= 8 then
    win[out] := (BitBuf.take (&mut c) (&mut b) 8).toUInt8
    blk.left := blk.left - 1
    return out + 1
  let n := storedLen c.len blk.left room
  copyFromCursor (&mut c) (&mut win) out n
  c.advance n
  blk.left := blk.left - n.toUInt64
  if n == 0 then
    b.ok := false
  return out + n

mp prove stored by
  mp_vcgen
  all_goals
    try (
        fail_if_success unfold stored.Post
        first
        | exact True.intro
        | exact absurd True.intro ‹¬True›
        | exact rfl
        | exact slice_start_bounds _ c
        | ( unfold BitBuf.take.Pre
            exact True.intro)
        | ( refine (?_ : (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
            first
            | exact window_pack_bounds_ite _ ‹_›
            | exact window_slice_inside_ite _ ‹_›
            | exact window_repack_bounds ‹_›
            | exact took_window_inside h_take.2 ‹_›
            | exact window_inside_step c _ (window_lo_hi_of_eq ‹_›)
            |
              exact
                copy_advance_bounds c
                  ⟨by
                    have := h_copyFromCursor.1
                    omega, by
                    have := h_copyFromCursor.2.1
                    omega, by omega⟩)
        | ((simp only [Window.start_lo, Window.start_hi, sizeMax]) <;> exact slice_start_bounds _ c)
        | ( try
              simp only [BitBuf.take.Post] at h_take
              have _ht := h_take.1
              clear h_take
            try simp only [storedLen.Post] at h_storedLen
            try
              simp only [stored.Pre, storedLen.Pre, BitBuf.take.Pre, copyFromCursor.Pre,
                copyFromCursor.Post, Window.start_lo, Window.start_hi, Slice.toList_toVector,
                decide_eq_true_eq, nat_beq_iff, u64_beq_iff, and_self, ↓reduceIte,
                Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, UInt64.le_iff_toNat_le,
                UInt64.toNat_ofNat, UInt64.toNat_ofNat', sizeMax] at *
            first
            | exact True.intro
            | exact absurd True.intro ‹¬True›
            | rfl
            | omega
            | ( have hci := c.inside
                simp only [sizeMax] at hci
                omega)
            | ( apply copy_advance_bounds c
                exact ⟨by omega, by omega, by omega⟩)
            | ( have hci := c.inside
                simp only [sizeMax] at hci
                try rw [mod_pow64_lt (by omega : _ < 2 ^ 64)] at *
                omega)))
  mp_case post =>
    dsimp only [stored.Post]
    try
      simp only [stored.Pre, storedLen.Post, BitBuf.take.Post, copyFromCursor.Post, Window.start_lo,
        Window.start_hi, Slice.toList_toVector, decide_eq_true_eq, nat_beq_iff, u64_beq_iff,
        and_self, ↓reduceIte, Scalar.toNat_usize, Scalar.toNat_u64, UInt64.le_iff_toNat_le,
        UInt64.toNat_ofNat, UInt64.toNat_ofNat', sizeMax] at *
  case post.then.then | post.then.else =>
    exact
      stored_done
        ⟨‹_›, h_pre.1, rfl,
          (by
            first
            | ( rw [if_pos ‹_›]
                rfl)
            | ( rw [if_neg ‹_›]
                rfl)),
          rfl, rfl⟩
  case post.else.then =>
    rw [h_then]
    exact stored_no_room ⟨by omega, by omega, rfl, rfl⟩
  case post.else.else.then =>
    try dsimp only [stored.Pre, BitBuf.take.Post] at h_pre h_take
    try simp only [Scalar.toNat_u64, UInt64.reduceToNat] at *
    refine stored_buf_byte (tookAt_of (.of ‹_› ‹_› ‹_›) h_take.2) ?_
    try dsimp only
    exact ⟨h_take.1, ‹_›, ‹_›, ‹_›, h_pre.1, rfl, rfl, u64_sub_one (by omega)⟩
  case post.else.else.else.then |
    post.else.else.else.else =>
    try dsimp only [stored.Pre, storedLen.Post] at h_pre h_storedLen
    try
      simp only [Window.start_lo, Window.start_hi, Slice.toList_toVector, and_self, ↓reduceIte,
        Scalar.toNat_usize, Scalar.toNat_u64, UInt64.toNat_ofNat, UInt64.toNat_ofNat', sizeMax] at *
    try rw [mod_pow64_lt (by omega : _ < 2 ^ 64)] at *
    have hcnt : b.count.toNat < 8 := by omega
    have hadv1 : x.lo = w.lo + r := by omega
    have hadv2 : x.hi = w.hi := by omega
    exact
      stored_copy (c1 := w) ⟨h_storedLen, h_pre.1, ‹_›, ‹_›, hcnt⟩
        ⟨copyFromCursorPost_of (.of ‹_› ‹_› ‹_›) h_copyFromCursor, ⟨hadv1, hadv2⟩,
          ⟨rfl, rfl, u64_sub_ofNat (by omega) (by omega)⟩, by
          dsimp only
          first
          | rw [if_pos ‹_›]
          | rw [if_neg ‹_›]⟩

/-! ## The decoder -/

-- Starts a stream at the next bit of `z.bits`, which a caller sets, since a stream may start in
-- the middle of its input.
set_option mp.autoProve false in
public mp def start (z : &mut Inflate) ensures
  z'.block = ⟨modeHeader, false, 0⟩ ∧ z'.bits = z.bits ∧ CodesInv z'.codes : Unit := do
  z.block := ⟨modeHeader, false, 0⟩
  z.codes.lenTab := lengthCodes.make ()
  z.codes.distTab := distCodes.make ()

mp prove start by
  mp_vcgen
  all_goals
    try
      simp_all [start.Pre, start.Post, lengthCodes.make.Pre, lengthCodes.make.Post,
        distCodes.make.Pre, distCodes.make.Post, modeHeader]
  exact ⟨rfl, rfl⟩

-- One part of a stream at `out`: a block's header, a stretch of a stored block up to `limit`, or
-- one code; gives the position after what it writes.
set_option mp.autoProve false in
public mp def inflate (c : &mut Reader UInt8) (b : &mut BitBuf) (blk : &mut Block) (k : &mut Codes)
  (win : &mut (Arr UInt8 98304)) (out : usize) (limit : usize) requires
  out + 258 ≤ limit ∧ limit ≤ 98304 ensures
  result ≤ limit ∧
    result ≤ 98304 ∧ InflateStepPost c_data c b blk k win out result c' b' blk' k' win' :
  usize := do
  if blk.mode == modeHeader then
    header (&mut c) (&mut b) (&mut blk) (&mut k)
    return out
  if blk.mode == modeStored then
    return stored (&mut c) (&mut b) (&mut blk) (&mut win) out (limit - out)
  if blk.mode == modeCodes then
    return code (&mut c) (&mut b) (&mut blk) (&k) (&mut win) out
  return out

mp prove inflate by
  mp_vcgen
  all_goals
    try
      first
      | exact True.intro
      | exact absurd True.intro ‹¬True›
      | exact slice_start_bounds _ c
      | ( refine (?_ : (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
          try
            simp only [Window.start_lo, Window.start_hi, Slice.toList_toVector, and_self,
              ↓reduceIte] at *
          first
          | ( refine window_pack_bounds _ ?_
              assumption)
          | ( refine window_slice_inside _ ?_
              assumption)
          | exact window_repack_bounds ‹_›
          | exact window_inside_step c _ (window_lo_hi_of_eq ‹_›))
  mp_case post =>
    dsimp only [inflate.Post]
    try dsimp only [header.Post] at h_header
    try dsimp only [stored.Post] at h_stored
    try dsimp only [code.Post] at h_code
    try
      simp only [Slice.toList_toVector, decide_eq_true_eq, u64_beq_iff, and_self, ↓reduceIte,
        UInt64.reduceToNat] at *
  case post.then =>
    exact
      inflate_header ⟨b, blk, k, win⟩ ⟨_, _, _, win⟩
        ⟨h_pre.1, h_pre.2.1, UInt64.toNat_inj.mp (by simpa [modeHeader] using h_then),
          headerPost_of (.of ‹_› ‹_› ‹_›) h_header⟩
  case post.else.then =>
    exact
      inflate_stored ⟨b, blk, k, win⟩
        ⟨h_pre.1, h_pre.2.1, UInt64.toNat_inj.mp (by simpa [modeStored] using h_then),
          storedPost_of (.of ‹_› ‹_› ‹_›) h_stored⟩
  case post.else.else.then =>
    exact
      inflate_code ⟨b, blk, k, win⟩
        ⟨h_pre.1, h_pre.2.1, UInt64.toNat_inj.mp (by simpa [modeCodes] using h_then),
          codePost_of (.of ‹_› ‹_› ‹_›) h_code⟩
  case post.else.else.else =>
    dsimp only [inflate.Pre, Window.start_lo, Window.start_hi] at h_pre ⊢
    have hd :=
      inflate_done (c' := c.start) ⟨b, blk, k, win⟩
        ⟨h_pre.1, h_pre.2.1,
          (fun h =>
            h_else
              (by
                rw [h, modeHeader]
                rfl)),
          (fun h =>
            h_else_2
              (by
                rw [h, modeStored]
                rfl)),
          (fun h =>
            h_else_3
              (by
                rw [h, modeCodes]
                rfl)),
          rfl, rfl⟩
    simpa only [Window.start_hi, eq_self_iff_true] using hd
  all_goals
    try clear h_header h_stored h_code
    try
      simp only [inflate.Pre, stored.Pre, code.Pre, Window.start_lo, Window.start_hi,
        Slice.toList_toVector, decide_eq_true_eq, u64_beq_iff, and_self, ↓reduceIte,
        Scalar.toNat_usize, UInt64.reduceToNat] at *
    first
    | exact True.intro
    | exact absurd True.intro ‹¬True›
    | ( have hci := c.inside
        simp only [sizeMax] at hci
        omega)

end Millipede.Examples.Deflate

mp unit
