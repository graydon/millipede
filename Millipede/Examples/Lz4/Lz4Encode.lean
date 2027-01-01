module

public import Millipede.Lib.Codec
public import Millipede.Examples.Lz4.Lz4EncodeProof

/-!
# The LZ4 block encoder

`encodeBlock` compresses a block of at most 65536 bytes greedily: at each position it looks up the
last position with the same four-byte hash in `hashes`, and takes a match there when the bytes
agree and the offset fits in two bytes. Any value in the table is safe, because a candidate is
checked before it is used. It keeps the rules of the format's end of a block, which the reference
decoder relies on: no match starts in the last `matchLimit` bytes, the last `lastLiterals` bytes
are literals, and an input of at most `matchLimit` bytes is a single run of literals.
`matchLength`, `putLiterals`, `putMatch` and `putExt` are its parts.

The compressor writes through a sticky writer, so it tests for room once, at the end. Each part's
contract says which bytes of `Spec.format` it appends while the writer's flag holds, and that a
writer with room for them keeps its flag, which is `Enc.Appends` of `Lz4EncodeProof`. The loop
invariant `Enc.Progress` says that the bytes written so far are whole sequences that decode to
the input before the literals not yet written, and that with the room of `Spec.compressBound` the
flag holds. So `encodeBlock.spec` says two things: an output with the room of
`Spec.compressBound` of the input is enough, and a block it writes is well-formed and decodes to
the input, `Spec.Encodes`.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Lz4

open Millipede

/-- The entries of the encoder's table of positions, one for each hash of four bytes. -/
public abbrev hashCount : Nat :=
  4096

/-- The multiplier of the hash of four bytes: Knuth's multiplicative constant, near `2^32` over the
golden ratio, as liblz4 uses. -/
public abbrev hashPrime : UInt64 :=
  2654435761

/-- The shift that keeps the high bits of the product of the hash. -/
public abbrev hashShift : UInt64 :=
  20

private theorem appends_of_bytes {ok ok' : Bool} {d d' : List UInt8} {lo lo' hi hi' : Nat}
    {bytes : List UInt8}
    (h :
      (ok' = true → ok = true ∧ written d' lo' = written d lo ++ bytes) ∧
        (ok = true → lo + bytes.length ≤ hi → ok' = true ∧ lo' = lo + bytes.length) ∧ hi' = hi) :
    Enc.Appends ⟨ok, written (d.map UInt8.toNat) lo, lo, hi⟩
      ⟨ok', written (d'.map UInt8.toNat) lo', lo', hi'⟩ bytes := by
  refine ⟨fun hok => ?_, h.2.1, h.2.2⟩
  obtain ⟨hok0, hw⟩ := h.1 hok
  refine ⟨hok0, ?_⟩
  rw [written_map, written_map, hw, List.map_append]

private theorem hash_idx_lt (v : UInt64) : ((v * 2654435761) >>> 20 % 4096).toNat < 4096 := by
  rw [UInt64.toNat_mod]
  exact Nat.mod_lt _ (by decide)

set_option mp.autoProve false in
mp def putExt (w : &mut StickyWriter UInt8) (rest : usize) requires rest ≤ blockMax ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Spec.extBytes rest) ∧
    (w.ok → w.pos + (rest / 255 + 1) ≤ w.end → w'.ok ∧ w'.pos = w.pos + (rest / 255 + 1)) ∧
    w'.end = w.end :
  Unit := do
  for _ in 0...<min (rest / 255) 258
      invariant pref _ =>
      (w_ok' → w_ok ∧ w'.bytes = w.bytes ++ List.replicate (min pref.length (rest / 255)) 255) ∧
        (w_ok →
          w.lo + (rest / 255 + 1) ≤ w.hi → w_ok' ∧ w'.lo = w.lo + min pref.length (rest / 255)) ∧
        w'.hi = w.hi do
    w.put extMore
  w.put (rest % extMore).toUInt8

mp prove putExt by
  mp_vcgen
  all_goals try have hsp := Range.split_usize hsplit
  all_goals
    try
      simp only [Lib.Writer.stickyPut.Post, Lib.Writer.stickyPut.Pre, putExt.Post, putExt.Pre,
        Spec.extBytes, Nat.zero_add, Nat.sub_zero, Millipede.length_range_usize,
        Slice.toList_ofVector, and_self, ↓reduceIte, Nat.le_refl, List.length_append,
        List.length_cons, List.length_nil, decide_eq_true_eq, Nat.not_le, Window.start_lo,
        Window.start_hi, Window.pos, Window.end, UInt8.reduceToNat, sizeMax] at *
  all_goals
    try
      fail_if_success show (_ = true → _) ∧ _
      try mp_arith
      try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
      done
  case loop_entry =>
    rw [Nat.zero_min, List.replicate_zero, List.append_nil, Nat.add_zero]
    exact ⟨fun h => ⟨h, rfl⟩, fun h _ => ⟨h, rfl⟩, True.intro⟩
  -- the loop ends early only once it has written all the bytes of 255
  case loop_step.then =>
    rw [show min 258 (rest / 255) = min pref.length (rest / 255) by omega]
    exact hinv
  case loop_step.else =>
    revert hinv
    revert h_stickyPut
    try simp only [*]
    intro h_stickyPut hinv
    have hsp1 := Lib.Codec.stickyPut_bytes (b := 255) h_stickyPut.1
    have hs :=
      Lib.Proof.sticky_loop_step
        ⟨by
          simp only [List.length_cons, List.length_nil]
          omega, hinv, hsp1⟩
    rw [Lib.Proof.replicate_min_succ (show pref.length < rest / 255 by omega)]
    refine ⟨hs.1, fun h hr => ?_, hs.2.2⟩
    have := hs.2.1 h hr
    simp only [List.length_cons, List.length_nil] at this
    exact ⟨this.1, by omega⟩
  case loop_exit =>
    have hmin : min 258 (rest / 255) = rest / 255 := by omega
    rw [hmin] at hinv
    revert hinv
    revert h_stickyPut
    try simp only [*]
    intro h_stickyPut hinv
    have hsp1 := Lib.Codec.stickyPut_bytes (b := UInt8.ofNat (rest % 255)) h_stickyPut.1
    have hs :=
      Lib.Proof.sticky_loop_step
        ⟨by
          simp only [List.length_cons, List.length_nil]
          omega, hinv, hsp1⟩
    simp only [List.length_cons, List.length_nil] at hs
    exact hs

-- The offset and the extension of the match length of a sequence.
set_option mp.autoProve false in
mp def putMatch (w : &mut StickyWriter UInt8) (offset : usize) (mlen : usize) requires
  offset < 65536 ∧ 4 ≤ mlen ∧ mlen ≤ 65536 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Spec.matchBytes offset mlen) ∧
    (w.ok →
      w.pos + (Spec.matchBytes offset mlen).length ≤ w.end →
      w'.ok ∧ w'.pos = w.pos + (Spec.matchBytes offset mlen).length) ∧
    w'.end = w.end :
  Unit := do
  Lib.Codec.stickyLE2 (&mut w) offset.toUInt64
  if mlen - minMatch >= nibbleMax then
    putExt (&mut w) (mlen - minMatch - nibbleMax)

mp prove putMatch by
  mp_vcgen
  all_goals
    simp only [putMatch.Pre, putMatch.Post, putExt.Pre, putExt.Post, Lib.Codec.stickyLE2.Pre,
      Lib.Codec.stickyLE2.Post, Spec.matchBytes, Spec.lengthExt, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero, Slice.toList_ofVector,
      Slice.toList_toVector, and_self, ↓reduceIte, decide_eq_true_eq, UInt64.toNat_ofNat',
      sizeMax] at *
  all_goals
    try
      fail_if_success show (_ = true → _) ∧ _
      try mp_arith
      try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
      done
  case post.else =>
    revert h_stickyLE2
    try simp only [*]
    intro h_stickyLE2
    rw [show offset % 18446744073709551616 = offset by omega, Lib.Proof.fmtLE_two_eq] at h_stickyLE2
    have hlt : ¬15 ≤ mlen - 4 := by omega
    simpa [hlt, List.length_cons, List.length_nil] using h_stickyLE2
  -- the extension of the match length, written after the offset
  case post.then =>
    revert h_stickyLE2
    revert h_putExt
    try simp only [*]
    intro h_putExt h_stickyLE2
    rw [show offset % 18446744073709551616 = offset by omega, Lib.Proof.fmtLE_two_eq] at h_stickyLE2
    have hlen : (Spec.extBytes (mlen - 4 - 15)).length = (mlen - 4 - 15) / 255 + 1 :=
      Enc.length_extBytes _
    rw [← hlen] at h_putExt
    have hc := Lib.Proof.sticky_chain h_stickyLE2 h_putExt
    simp only [↓reduceIte, List.length_cons, List.length_nil, Enc.length_extBytes, List.cons_append,
      List.nil_append] at hc ⊢
    refine ⟨hc.1, fun h hr => ?_, hc.2.2⟩
    have := hc.2.1 h (by omega)
    exact ⟨this.1, by omega⟩

-- The four bytes at `i` as a little-endian number, which the compressor hashes and compares.
set_option mp.autoProve false in
public mp def read4 (s : &[UInt8]) (i : usize) requires i + 4 ≤ s.len ensures
  result = Enc.quad s.toList i : UInt64 :=
  s[i].toUInt64 ||| s[i + 1].toUInt64 <<< 8 ||| s[i + 2].toUInt64 <<< 16 |||
    s[i + 3].toUInt64 <<< 24

mp prove read4 by
  mp_vcgen
  case post =>
    simp only [read4.Post, Nat.zero_add]
    rw [Enc.toNat_read4 _ _ (by omega)]
    simp only [Slice.toList_toVector]
  all_goals mp_arith [read4.Pre]

-- The length of the match between `a` and `b`, at least the four bytes already compared and at
-- most `limit`, over which the bytes at the two positions agree.
set_option mp.autoProve false in
public mp def matchLength (src : &[UInt8]) (a : usize) (b : usize) (limit : usize) requires
  a < b ∧ b + limit ≤ src.len ∧ 4 ≤ limit ∧ limit ≤ 65536 ensures
  4 ≤ result ∧ result ≤ limit ∧ ∀ j, 4 ≤ j → j < result → src.toList[a + j]? = src.toList[b + j]? :
  usize := do
  let mut k : usize := minMatch
  for _ in 0...<blockMax
      invariant pref _ =>
      4 ≤ k' ∧ k' ≤ limit ∧ ∀ j, 4 ≤ j → j < k' → src.toList[a + j]? = src.toList[b + j]? do
    if k >= limit then
      break
    if src[a + k] != src[b + k] then
      break
    k := k + 1
  k

mp prove matchLength by
  mp_vcgen
  case loop_entry =>
    simp only [matchLength.Pre] at *
    refine ⟨by omega, by omega, fun j hj1 hj2 => by omega⟩
  case loop_step.then | loop_step.else.then |
    loop_exit =>
    try simp only [matchLength.Post] at *
    exact hinv
  case loop_step.else.else =>
    obtain ⟨h4, hl, heq⟩ := hinv
    simp only [bne_iff_ne, ne_eq, Decidable.not_not, Nat.zero_add, decide_eq_true_eq,
      Nat.not_le] at *
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    by_cases hj : j < k'
    · exact heq j hj1 hj
    · obtain rfl : j = k' := by omega
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simpa [Slice.toVector] using ‹src.toVector[a + j] = src.toVector[b + j]›
  all_goals mp_arith [matchLength.Pre]

-- The token of a sequence with `litLen` literals and the match nibble `mTok`, then the extension
-- of the literal length.
set_option mp.autoProve false in
mp def putToken (w : &mut StickyWriter UInt8) (litLen : usize) (mTok : UInt8) requires
  litLen ≤ blockMax ∧ mTok < 16 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Enc.tokenBytes litLen mTok) ∧
    (w.ok →
      w.pos + (Enc.tokenBytes litLen mTok).length ≤ w.end →
      w'.ok ∧ w'.pos = w.pos + (Enc.tokenBytes litLen mTok).length) ∧
    w'.end = w.end :
  Unit := do
  let litTok := if litLen < nibbleMax then litLen else nibbleMax
  w.put (litTok * 16 + mTok.toUsize).toUInt8
  if litLen >= nibbleMax then
    putExt (&mut w) (litLen - nibbleMax)

mp prove putToken by
  mp_vcgen
  all_goals
    simp only [putToken.Pre, putToken.Post, putExt.Pre, putExt.Post, Lib.Writer.stickyPut.Pre,
      Lib.Writer.stickyPut.Post, Enc.tokenBytes, Spec.lengthExt, Window.pos, Window.end,
      Window.start_lo, Window.start_hi, Nat.zero_add, Nat.sub_zero, Slice.toList_ofVector,
      Slice.toList_toVector, and_self, ↓reduceIte, decide_eq_true_eq, sizeMax] at *
  all_goals
    try
      fail_if_success show (_ = true → _) ∧ _
      try mp_arith
      try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
      done
  case post.then.then =>
    exfalso
    omega
  case post.then.else =>
    revert h_stickyPut
    try simp only [*]
    intro h_stickyPut
    have h1 := Lib.Codec.stickyPut_bytes (b := UInt8.ofNat (litLen * 16 + mTok.toNat)) h_stickyPut.1
    simp only [↓reduceIte, List.length_cons, List.length_nil,
      show min litLen 15 = litLen by omega] at h1 ⊢
    exact ⟨h1.1, fun h hr => h1.2.1 h (by omega), h1.2.2⟩
  -- the extension of the literal length, written after the token
  case post.else.then =>
    revert h_stickyPut
    revert h_putExt
    try simp only [*]
    intro h_putExt h_stickyPut
    have hlen : (Spec.extBytes (litLen - 15)).length = (litLen - 15) / 255 + 1 :=
      Enc.length_extBytes _
    rw [← hlen] at h_putExt
    have h1 := Lib.Codec.stickyPut_bytes (b := UInt8.ofNat (15 * 16 + mTok.toNat)) h_stickyPut.1
    have hc := Lib.Proof.sticky_chain h1 h_putExt
    simp only [↓reduceIte, List.length_cons, List.length_nil, Enc.length_extBytes, List.cons_append,
      List.nil_append,
      show (15 * 16 + mTok.toNat).toUInt8 = UInt8.ofNat (15 * 16 + mTok.toNat) from rfl,
      show min litLen 15 = 15 by omega] at hc ⊢
    refine ⟨hc.1, fun h hr => ?_, hc.2.2⟩
    have := hc.2.1 h (by omega)
    exact ⟨this.1, by omega⟩
  case post.else.else =>
    exfalso
    omega

-- The token of a sequence, with the match nibble `mTok`, then its literals.
set_option mp.autoProve false in
mp def putLiterals (w : &mut StickyWriter UInt8) (lits : &[UInt8]) (mTok : UInt8) requires
  lits.len ≤ 65536 ∧ mTok < 16 ensures
  (w'.ok → w.ok ∧ w'.bytes = w.bytes ++ Spec.literalBytes lits.toList mTok) ∧
    (w.ok →
      w.pos + (Spec.literalBytes lits.toList mTok).length ≤ w.end →
      w'.ok ∧ w'.pos = w.pos + (Spec.literalBytes lits.toList mTok).length) ∧
    w'.end = w.end :
  Unit := do
  putToken (&mut w) lits.len mTok
  Lib.Codec.stickyBytes (&mut w) lits

mp prove putLiterals by
  mp_vcgen
  all_goals
    simp only [putLiterals.Pre, putLiterals.Post, putToken.Pre, putToken.Post,
      Lib.Codec.stickyBytes.Pre, Lib.Codec.stickyBytes.Post, Enc.literalBytes_eq,
      List.length_append, Window.pos, Window.end, Window.start_lo, Window.start_hi, Nat.zero_add,
      Nat.sub_zero, Slice.toList_ofVector, Slice.toList_toVector, Slice.len, and_self, ↓reduceIte,
      sizeMax] at *
  all_goals
    try
      fail_if_success show (_ = true → _) ∧ _
      try mp_arith
      try grind only [Slice.bounded, Window.inside, Vector.length_toList, sizeMax]
      done
  case post =>
    revert h_putToken
    revert h_stickyBytes
    try simp only [*]
    intro h_stickyBytes h_putToken
    exact Lib.Proof.sticky_chain h_putToken h_stickyBytes

-- The literals start at `anchor` and the search is at `pos`. The invariant is `Enc.Progress`.
set_option mp.autoProve false in
public mp def encodeBlock (src : &[UInt8]) (hashes : &mut (Arr UInt64 hashCount))
  (dst : &mut [UInt8]) requires src.len ≤ 65536 ensures
  (Spec.compressBound src.len ≤ dst.len → ∃ k, result = ok k) ∧
    ∀ k, result = ok k → k ≤ dst.len ∧ Spec.Encodes src.toList (dst'.toList.take k) :
  Result Unit usize := do
  let len := src.len
  let mut w := dst.stickyWriter
  let mut anchor : usize := 0
  let mut pos : usize := 0
  if len > matchLimit then
    for _ in 0...<blockMax
        invariant pref _ =>
        Enc.Progress src.toList dst.len anchor' pos'
          ⟨w_ok', written (dst'.toList.map UInt8.toNat) w'.lo, w'.lo, w'.hi⟩ do
      if pos + matchLimit > len then
        break
      let v := read4 src pos
      let h := ((v *% hashPrime) >>> hashShift) % hashCount
      let cand := hashes[h.toUsize]
      hashes[h.toUsize] := pos.toUInt64
      if
          cand < pos.toUInt64 && pos.toUInt64 - cand < offsetLimit &&
            read4 src cand.toUsize == v then
        let start := cand.toUsize
        let mlen := matchLength src start pos (len - pos - lastLiterals)
        putLiterals (&mut w) (&src[anchor...<pos])
            (if mlen - minMatch < nibbleMax then (mlen - minMatch).toUInt8 else nibbleMax)
        putMatch (&mut w) (pos - start) mlen
        pos := pos + mlen
        anchor := pos
      else
        pos := pos + 1
  putLiterals (&mut w) (&src[anchor...<len]) 0
  w.finish

private theorem encodeBlock_close_ok {src out : List UInt8} {lo room : Nat} (hlo : lo ≤ room)
    (hc : ∀ bs, written (out.map UInt8.toNat) lo = bs.map UInt8.toNat → Spec.Encodes src bs) :
    (Spec.compressBound src.length ≤ room → ∃ k, (ok lo : Result Unit usize) = ok k) ∧
      ∀ k, (ok lo : Result Unit usize) = ok k → k ≤ room ∧ Spec.Encodes src (out.take k) := by
  refine ⟨fun _ => ⟨lo, rfl⟩, fun k hk => ?_⟩
  cases hk
  exact ⟨hlo, hc _ (by simp [written, List.map_take])⟩

private theorem encodeBlock_close_err {src out : List UInt8} {room : Nat}
    (hno : ¬Spec.compressBound src.length ≤ room) :
    (Spec.compressBound src.length ≤ room → ∃ k, (err () : Result Unit usize) = ok k) ∧
      ∀ k, (err () : Result Unit usize) = ok k → k ≤ room ∧ Spec.Encodes src (out.take k) :=
  ⟨fun hroom => absurd hroom hno, fun _ hk => by cases hk⟩

private theorem encodeBlock_mTok_lt {r : Nat} (h : r - 4 < 15) :
    (UInt8.ofNat (r - 4)).toNat = min (r - 4) 15 := by
  simp only [UInt8.toNat_ofNat']
  omega

private theorem encodeBlock_mTok_ge {r : Nat} (h : ¬r - 4 < 15) :
    UInt8.toNat 15 = min (r - 4) 15 := by
  simp only [UInt8.reduceToNat]
  omega

private theorem encodeBlock_init_hw {lo0 lo hi hi0 : Nat} {d d' bs : List UInt8} {ok' : Bool}
    (h1 : ok' = true → written d' lo = written d lo0 ++ bs)
    (h2 : True → lo0 + bs.length ≤ hi0 → ok' = true ∧ lo = lo0 + bs.length) (h3 : hi = hi0) :
    Enc.Appends ⟨true, written (d.map UInt8.toNat) lo0, lo0, hi0⟩
      ⟨ok', written (d'.map UInt8.toNat) lo, lo, hi⟩ bs :=
  ⟨fun hb =>
    ⟨rfl, by simpa [written_map, List.map_append] using congrArg (List.map UInt8.toNat) (h1 hb)⟩,
    fun _ hr => h2 trivial hr, h3⟩

/-- Initial `Enc.Progress` invariant before any iterations of the match-search loop. -/
private theorem encodeBlock_init_progress {src d : List UInt8} {room : Nat} :
    Enc.Progress src room 0 0 ⟨true, written (d.map UInt8.toNat) 0, 0, room⟩ :=
  Enc.Progress.init (by simp [written])

/-- Close `encodeBlock` on an `ok` finish from an `Enc.Progress` invariant and trailing literals. -/
private theorem encodeBlock_close_inv_ok {src out : List UInt8} {anchor pos room lo hi : Nat}
    {w0 : Enc.WriterView} (hinv : Enc.Progress src room anchor pos w0)
    (hw :
      Enc.Appends w0 ⟨true, written (out.map UInt8.toNat) lo, lo, hi⟩
        (Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0))
    (hlo : lo ≤ room) :
    (Spec.compressBound src.length ≤ room → ∃ k, (ok lo : Result Unit usize) = ok k) ∧
      ∀ k, (ok lo : Result Unit usize) = ok k → k ≤ room ∧ Spec.Encodes src (out.take k) :=
  encodeBlock_close_ok hlo ((hinv.close hw (List.take_of_length_le (by simp))).1 rfl)

/-- Close `encodeBlock` on an `err` finish from an `Enc.Progress` invariant and trailing literals. -/
private theorem encodeBlock_close_inv_err {src out : List UInt8} {anchor pos room lo hi : Nat}
    {w0 : Enc.WriterView} (hinv : Enc.Progress src room anchor pos w0)
    (hw :
      Enc.Appends w0 ⟨false, written (out.map UInt8.toNat) lo, lo, hi⟩
        (Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0)) :
    (Spec.compressBound src.length ≤ room → ∃ k, (err () : Result Unit usize) = ok k) ∧
      ∀ k, (err () : Result Unit usize) = ok k → k ≤ room ∧ Spec.Encodes src (out.take k) :=
  encodeBlock_close_err (fun h => by cases (hinv.close hw (List.take_of_length_le (by simp))).2 h)

/-- Close `encodeBlock` on an `ok` finish when the match-search loop was skipped. -/
private theorem encodeBlock_close_init_ok {src d d' : List UInt8} {lo hi hi0 : Nat}
    (h :
      (True → written d' lo = written d 0 ++ Spec.literalBytes src 0) ∧
        (True →
          0 + (Spec.literalBytes src 0).length ≤ hi0 →
          True ∧ lo = 0 + (Spec.literalBytes src 0).length) ∧
        hi = hi0)
    (hlo : lo ≤ hi0) :
    (Spec.compressBound src.length ≤ hi0 → ∃ k, (ok lo : Result Unit usize) = ok k) ∧
      ∀ k, (ok lo : Result Unit usize) = ok k → k ≤ hi0 ∧ Spec.Encodes src (d'.take k) :=
  encodeBlock_close_inv_ok encodeBlock_init_progress
    (by
      simpa using
        encodeBlock_init_hw (fun _ => h.1 trivial) (fun _ hr => ⟨rfl, (h.2.1 trivial hr).2⟩) h.2.2)
    hlo

/-- Close `encodeBlock` on an `err` finish when the match-search loop was skipped. -/
private theorem encodeBlock_close_init_err {src d d' : List UInt8} {lo hi hi0 : Nat}
    (h :
      (false = true → written d' lo = written d 0 ++ Spec.literalBytes src 0) ∧
        (True →
          0 + (Spec.literalBytes src 0).length ≤ hi0 →
          false = true ∧ lo = 0 + (Spec.literalBytes src 0).length) ∧
        hi = hi0) :
    (Spec.compressBound src.length ≤ hi0 → ∃ k, (err () : Result Unit usize) = ok k) ∧
      ∀ k, (err () : Result Unit usize) = ok k → k ≤ hi0 ∧ Spec.Encodes src (d'.take k) :=
  encodeBlock_close_inv_err encodeBlock_init_progress
    (by simpa using encodeBlock_init_hw h.1 h.2.1 h.2.2)

/-- Close `encodeBlock` on an `ok` finish from an `Enc.Progress` invariant and `putLiterals`. -/
private theorem encodeBlock_close_inv_ok' {src d d' : List UInt8}
    {anchor pos lo0 lo hi0 hi room : Nat} {ok0 : Bool}
    (hinv : Enc.Progress src room anchor pos ⟨ok0, written (d.map UInt8.toNat) lo0, lo0, hi0⟩)
    (h :
      (True →
          ok0 = true ∧
            written d' lo =
              written d lo0 ++ Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0) ∧
        (ok0 = true →
          lo0 + (Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0).length ≤ hi0 →
          True ∧
            lo =
              lo0 + (Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0).length) ∧
        hi = hi0)
    (hlo : lo ≤ room) :
    (Spec.compressBound src.length ≤ room → ∃ k, (ok lo : Result Unit usize) = ok k) ∧
      ∀ k, (ok lo : Result Unit usize) = ok k → k ≤ room ∧ Spec.Encodes src (d'.take k) :=
  encodeBlock_close_inv_ok hinv
    (appends_of_bytes ⟨fun _ => h.1 trivial, fun hok hr => ⟨rfl, (h.2.1 hok hr).2⟩, h.2.2⟩) hlo

/-- Close `encodeBlock` on an `err` finish from an `Enc.Progress` invariant and `putLiterals`. -/
private theorem encodeBlock_close_inv_err' {src d d' : List UInt8}
    {anchor pos lo0 lo hi0 hi room : Nat} {ok0 : Bool}
    (hinv : Enc.Progress src room anchor pos ⟨ok0, written (d.map UInt8.toNat) lo0, lo0, hi0⟩)
    (h :
      (false = true →
          ok0 = true ∧
            written d' lo =
              written d lo0 ++ Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0) ∧
        (ok0 = true →
          lo0 + (Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0).length ≤ hi0 →
          false = true ∧
            lo =
              lo0 + (Spec.literalBytes ((src.drop anchor).take (src.length - anchor)) 0).length) ∧
        hi = hi0) :
    (Spec.compressBound src.length ≤ room → ∃ k, (err () : Result Unit usize) = ok k) ∧
      ∀ k, (err () : Result Unit usize) = ok k → k ≤ room ∧ Spec.Encodes src (d'.take k) :=
  encodeBlock_close_inv_err hinv (appends_of_bytes ⟨h.1, h.2.1, h.2.2⟩)

/-- One match-emission step of `encodeBlock` combining literals and match token output. -/
private theorem encodeBlock_match_appends {w0 w1 w2 : Enc.WriterView} {lits matchBs : List UInt8}
    (h1 : Enc.Appends w0 w1 lits) (h2 : Enc.Appends w1 w2 matchBs) :
    Enc.Appends w0 w2 (lits ++ matchBs) :=
  Enc.Appends.trans h1 h2

mp prove encodeBlock by
  mp_vcgen
  all_goals
    try
      show Lean.Order.bot _
      exfalso
      simp only [hash_idx_lt, UInt64.reduceToNat, Scalar.toNat_usize, Scalar.bound,
        Scalar.toNat_u64, sizeMax] at *
      omega
  all_goals
    try
      fail_if_success show Enc.Progress src.toList dst.len _ _ _
      fail_if_success unfold encodeBlock.Post
      fail_if_success show (_ → ∃ k, _) ∧ _
      try have := hinv.order
      try have := hinv.inside
      simp only [encodeBlock.Pre, putLiterals.Pre, putMatch.Pre, matchLength.Pre, matchLength.Post,
        read4.Pre, sizeMax, hash_idx_lt, Slice.len, Nat.zero_add, Nat.sub_zero,
        Slice.toList_toVector, Slice.toList_ofVector, Vector.length_toList, Lib.Proof.ite_slice_eq,
        UInt8.toNat_ofNat', UInt8.reduceToNat, and_self, ↓reduceIte, UInt64.toNat_ofNat',
        UInt64.reduceToNat, Scalar.toNat_usize, Scalar.bound, Scalar.toNat_u64,
        decide_eq_true_eq] at *
      try simp only [*, Vector.length_toList, List.length_take, List.length_drop]
      try omega
      try
        grind only [Slice.bounded, Window.inside, Range.bounds_of_split, Enc.Progress.order,
          Enc.Progress.inside, Vector.length_toList, List.length_take, List.length_drop, sizeMax,
          hash_idx_lt]
      done
  case loop_step.then.then => exact hinv
  all_goals
    mp_split_hyps
    simp only [read4.Post, matchLength.Post, putLiterals.Post, putMatch.Post, encodeBlock.Post,
      Slice.toList_ofVector, Slice.toList_toVector, Lib.Proof.ite_slice_eq, and_self, ↓reduceIte,
      Nat.zero_add, Nat.add_zero, Nat.sub_zero, true_and, Scalar.toNat_usize, Scalar.toNat_u64,
      beq_iff_eq, decide_eq_true_eq] at *
  case loop_entry.then => exact Enc.Progress.init (by simp [*, written])
  case loop_step.then.else.then.then.then.then |
    loop_step.then.else.then.then.then.else =>
    try rw [encodeBlock_mTok_lt (by omega)] at h_putLiterals
    try rw [encodeBlock_mTok_ge (by omega)] at h_putLiterals
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h_then_2),
      UInt64.toNat_ofNat', UInt64.reduceToNat, Window.pos, Window.end, sizeMax] at *
    obtain ⟨hlong, hlimit, hrest⟩ := h_matchLength
    simp only [*] at h_putLiterals h_putMatch hrest ⊢
    exact
      hinv.extend
        (Enc.Match.ofSearch ⟨by omega, by omega, by grind only, by omega, hlong, hlimit, hrest⟩)
        (encodeBlock_match_appends (appends_of_bytes ⟨h_putLiterals.1, h_putLiterals.2.1, rfl⟩)
          (appends_of_bytes ⟨h_putMatch.1, h_putMatch.2.1, rfl⟩))
  all_goals try exact hinv.skip (by omega)
  all_goals try contradiction
  all_goals
    have := w.inside
    try simp only [Bool.not_eq_true] at *
    try simp only [Window.pos, Window.end, UInt8.reduceToNat, Slice.len, *] at h_putLiterals ⊢
    try exact encodeBlock_close_inv_ok' hinv h_putLiterals (by omega)
    try exact encodeBlock_close_inv_err' hinv h_putLiterals
    try exact encodeBlock_close_init_ok h_putLiterals (by omega)
    try exact encodeBlock_close_init_err h_putLiterals

end Millipede.Examples.Lz4

mp unit
