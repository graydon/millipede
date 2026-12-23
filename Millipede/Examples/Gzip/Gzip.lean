module

public import Millipede.Examples.Gzip.Inflate
public import Millipede.Examples.Net.Udp
public import Millipede.Examples.Gzip.GzipDecodeProof

/-!
# The gzip container

A gzip file (RFC 1952) is a run of members, each a header, a DEFLATE stream and a trailer of the
CRC-32 and the length modulo `2^32` of the bytes the stream decompresses to. The header is ten
bytes, the magic `1f 8b`, the method 8, a byte of flags, a time, two bytes the reader ignores, and
the optional fields the flags name: extra bytes after their two-byte length, a file name and a
comment each ended by a zero byte, and a CRC of the header in two bytes.

`readMember` reads members from a buffer of input into a window of output, through one bit
cursor, so a header, a stream and a trailer are read alike and a member may start in the middle
of a byte the stream's last block ended in. It stops where a decoder of a stream alone would,
when the input runs short of the longest block header or the window of room for the longest copy,
and after a trailer, so that a program writes out the member's bytes and checks them against the
trailer before it reads the next member. `Gunzip` holds the reader's state between calls: the
phase of the member, where its header is, the decoder, the positions in the two buffers, and the
trailer.

The functions around it serve a program that streams: `compact` moves the unread input to the
front of its buffer, `crcRange` adds a stretch of the window to the CRC, `slide` keeps the last
32768 bytes of the window, as far as a distance reaches, and `verdict` compares a member's
trailer with what was written.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Deflate

open Millipede Millipede.Lib Millipede.Examples.Udp

/-! ## The reader's state -/

/-- The next bytes are a member's header. -/
@[expose] public def phaseHeader : UInt64 := 0
/-- The next bits are a member's DEFLATE stream. -/
@[expose] public def phaseData : UInt64 := 1
/-- The next bytes are a member's trailer. -/
@[expose] public def phaseTrailer : UInt64 := 2
/-- The member has been read, and its trailer waits to be checked. -/
@[expose] public def phaseCheck : UInt64 := 3
/-- The input is malformed. -/
@[expose] public def phaseError : UInt64 := 4

/-- Where a reader is in a member's header. This is data. -/
public structure GzHeader where
  /-- the next field: 0 to 9 the fixed bytes, 10 and 11 the length of the extra field, 12 its
  bytes, 13 the name, 14 the comment, 15 and 16 the header's CRC, 17 the end -/
  state : UInt64
  /-- the byte of flags -/
  flg : UInt64
  /-- the bytes of the extra field not yet read -/
  skip : UInt64
  deriving Data

/-- The positions in a program's two buffers. This is data. -/
public structure Positions where
  /-- the next byte of the input buffer to read -/
  inPos : UInt64
  /-- the number of bytes the input buffer holds -/
  inLen : UInt64
  /-- the input ends with the bytes the buffer holds -/
  eof : Bool
  /-- the next byte of the window to write -/
  outPos : UInt64
  /-- the position in the window at which a call stops writing -/
  limit : UInt64
  deriving Data

/-- What a member's trailer says. This is data. -/
public structure Trailer where
  /-- the CRC-32 of the member's bytes -/
  crc : UInt64
  /-- their number modulo `2^32` -/
  size : UInt64
  deriving Data

/-- A gzip reader between calls. This is data. -/
public structure Gunzip where
  /-- one of the phases above -/
  phase : UInt64
  /-- where the header is -/
  head : GzHeader
  /-- the DEFLATE decoder -/
  z : Inflate
  /-- the positions in the buffers -/
  pos : Positions
  /-- the trailer, once read -/
  want : Trailer
  deriving Data

/-- Snapshot of a `Gunzip` reader for pure proof statements. -/
@[expose] public def Gunzip.snap (g : Gunzip) : GzSnap :=
  ⟨g.phase, g.head.state, g.head.flg, g.head.skip, g.z,
    g.pos.inPos, g.pos.inLen, g.pos.eof, g.pos.outPos, g.pos.limit,
    g.want.crc, g.want.size⟩

/-! ## Headers and trailers -/

set_option mp.autoProve false in
-- The first field from `s` on that the flags `flg` ask for, or the end of the header.
mp def fieldFrom (flg : UInt64) (s : UInt64)
    ensures result = fieldFromSpec flg s : UInt64 :=
  if s ≤ 10 && flg &&& 4 != 0 then 10
  else if s ≤ 13 && flg &&& 8 != 0 then 13
  else if s ≤ 14 && flg &&& 16 != 0 then 14
  else if s ≤ 15 && flg &&& 2 != 0 then 15
  else 17

set_option mp.autoProve false in
-- One byte of a header; gives false when it is not one a header may hold there.
mp def headerByte (h : &mut GzHeader) (x : UInt64)
    ensures HeaderBytePost h.state h.flg h.skip (UInt64.ofNat x) result h'.state h'.flg h'.skip :
    Bool := do
  let s := h.state
  if s == 0 then
    h.state := 1
    return x == 31
  if s == 1 then
    h.state := 2
    return x == 139
  if s == 2 then
    h.state := 3
    return x == 8
  if s == 3 then
    h.flg := x
    h.state := 4
    return x &&& 224 == 0
  if s < 9 then
    h.state := s + 1
  else if s == 9 then
    h.state := fieldFrom h.flg 10
  else if s == 10 then
    h.skip := x
    h.state := 11
  else if s == 11 then
    h.skip := h.skip % 256 + x % 256 * 256
    h.state := if h.skip == 0 then fieldFrom h.flg 13 else 12
  else if s == 12 then
    h.skip := h.skip -% 1
    if h.skip == 0 then h.state := fieldFrom h.flg 13
  else if s == 13 then
    if x == 0 then h.state := fieldFrom h.flg 14
  else if s == 14 then
    if x == 0 then h.state := fieldFrom h.flg 15
  else if s == 15 then
    h.state := 16
  else
    h.state := 17
  return true

set_option mp.autoProve false in
-- The trailer, after the stream's last block, from the next whole byte.
mp def readTrailer (c : &mut Reader UInt8) (b : &mut BitBuf) (t : &mut Trailer)
    ensures TrailerPost c_data c b t'.crc.toNat t'.size.toNat c' b' : Unit := do
  BitBuf.align (&mut b)
  t.crc := BitBuf.take (&mut c) (&mut b) 32
  t.size := BitBuf.take (&mut c) (&mut b) 32

/-! ## The reader -/

set_option mp.autoProve false in
-- Starts a member: its header from the first byte, its output window empty, and a new decoder.
public mp def startMember (g : &mut Gunzip)
    ensures g'.phase = phaseHeader ∧ g'.head = ⟨0, 0, 0⟩ ∧
      g'.pos.outPos = 0 ∧ g'.pos.limit = 65536 ∧
      g'.pos.inPos = g.pos.inPos ∧ g'.pos.inLen = g.pos.inLen ∧
      g'.pos.eof = g.pos.eof ∧
      g'.z.block = ⟨modeHeader, false, 0⟩ ∧ CodesInv g'.z.codes ∧
      g'.z.bits = g.z.bits : Unit := do
  g.phase := phaseHeader
  g.head := ⟨0, 0, 0⟩
  g.pos.outPos := 0
  g.pos.limit := 65536
  start (&mut g.z)

private def arr65536Slice (src : Arr UInt8 65536) : Slice UInt8 :=
  ⟨src.toList, by simp [sizeMax]⟩

private def readMemberInv (g : Gunzip) (src : Arr UInt8 65536) (win : Arr UInt8 98304)
    (pref suff : List Nat) (out' : Nat) (c' : Window 0 65536)
    (g' : Gunzip) (win' : Arr UInt8 98304) : Prop :=
  g.pos.inLen.toNat ≤ 65536 → g.pos.inPos.toNat ≤ g.pos.inLen.toNat →
  g.pos.limit.toNat ≤ 98304 → g.pos.outPos.toNat ≤ g.pos.limit.toNat →
  g.phase.toNat ≤ 2 →
  ∀ p0 : Phase, MemberStateInv g.snap win p0 →
    ReadMemberLoopInv (arr65536Slice src) src g.snap p0 pref suff out'
      ⟨c'.lo, c'.hi, by
        have := c'.inside
        simpa [arr65536Slice, Slice.len] using this⟩
      { g'.snap with outPos := UInt64.ofNat out' } win'

set_option mp.autoProve false in
-- Reads members from `src[g.pos.inPos]` up to `g.pos.inLen` into the window from `g.pos.outPos`
-- up to `g.pos.limit`, and leaves both positions after what it has done.
public mp def readMember (g : &mut Gunzip) (src : &(Arr UInt8 65536))
    (win : &mut (Arr UInt8 98304))
    ensures ReadMemberPost g.snap src win g'.snap win' : Unit := do
  let p := g.pos
  if p.inLen > 65536 then
    g.phase := phaseError
    return
  if p.inPos > p.inLen then
    g.phase := phaseError
    return
  if p.limit > 98304 then
    g.phase := phaseError
    return
  if p.outPos > p.limit then
    g.phase := phaseError
    return
  let mut c := src.reader
  c.dropBack (65536 - p.inLen.toUsize)
  c.advance p.inPos.toUsize
  let limit := p.limit.toUsize
  let mut out := p.outPos.toUsize
  -- each iteration reads a bit or ends a block, and a block's end is followed by a header
  let budget := c.len * 16 + 256
  for _ in 0...<min budget 1048832
      invariant pref suff => readMemberInv g src win pref suff out' c' g' win' do
    if g.phase > phaseTrailer then break
    if !p.eof then
      if c.len < 1024 then break
    if out > limit then break
    if limit - out < 258 then break
    if g.phase == phaseHeader then
      let x := BitBuf.take (&mut c) (&mut g.z.bits) 8
      if !headerByte (&mut g.head) x then
        g.phase := phaseError
      else if g.head.state == 17 then
        g.phase := phaseData
    else if g.phase == phaseData then
      out := inflate (&mut c) (&mut g.z.bits) (&mut g.z.block) (&mut g.z.codes)
        (&mut win) out limit
      if g.z.block.mode == modeEnd then
        g.phase := phaseTrailer
      else if g.z.block.mode == modeError then
        g.phase := phaseError
    else
      readTrailer (&mut c) (&mut g.z.bits) (&mut g.want)
      g.phase := phaseCheck
    if !g.z.bits.ok then g.phase := phaseError
  let restLen := c.len
  let rest := restLen.toUInt64
  if rest > p.inLen then
    g.phase := phaseError
    return
  if out > 98304 then
    g.phase := phaseError
    return
  g.pos.inPos := p.inLen - rest
  g.pos.outPos := out.toUInt64

/-! ## Around the reader -/

set_option mp.autoProve false in
-- Moves the unread input to the front of the buffer.
public mp def compact (src : &mut (Arr UInt8 65536)) (p : &mut Positions)
    ensures (p.inPos.toNat ≤ p.inLen.toNat ∧ p.inLen.toNat ≤ 65536) →
      inBufSlice src' 0 p'.inLen.toNat = inBufSlice src p.inPos.toNat p.inLen.toNat ∧
      p'.inLen.toNat = p.inLen.toNat - p.inPos.toNat ∧
      p'.inPos = 0 ∧ p'.eof = p.eof ∧ p'.outPos = p.outPos ∧ p'.limit = p.limit : Unit := do
  if p.inPos > p.inLen || p.inLen > 65536 then return
  let base := p.inPos.toUsize
  let n := p.inLen.toUsize - base
  for i in 0...<min n 65536 do
    src[i] := src[base + i]
  p.inLen := n.toUInt64
  p.inPos := 0

set_option mp.autoProve false in
-- The CRC `crc` after the bytes of the window from `lo` up to `hi`, which are at most 65536.
public mp def crcRange (win : &(Arr UInt8 98304)) (lo : UInt64) (hi : UInt64) (crc : UInt64)
    ensures (lo ≤ hi ∧ hi ≤ 98304 ∧ hi - lo ≤ 65536) →
      result = (crcFold crc.toUInt64 (WindowSlice win lo hi)).toNat : UInt64 := do
  if lo > hi || hi > 98304 || hi - lo > 65536 then return crc
  let tab := crcTab.make ()
  crc32 (&tab) (&win[lo.toUsize...<hi.toUsize]) crc

set_option mp.autoProve false in
-- Keeps the last 32768 bytes of the window at its front, and sets the limit of the next call.
public mp def slide (win : &mut (Arr UInt8 98304)) (p : &mut Positions)
    ensures p.outPos.toNat ≤ 98304 →
      ∀ hist : List UInt8, WindowMatches hist p.outPos.toNat win →
        WindowMatches hist p'.outPos.toNat win' ∧
        p'.outPos.toNat ≤ 32768 ∧ p'.limit.toNat = p'.outPos.toNat + 65536 ∧
        p'.inPos = p.inPos ∧ p'.inLen = p.inLen ∧ p'.eof = p.eof : Unit := do
  if p.outPos > 98304 then return
  let out := p.outPos.toUsize
  if out > 32768 then
    let base := out - 32768
    for i in 0...<min out 32768 do
      win[i] := win[base + i]
    p.outPos := 32768
  p.limit := p.outPos + 65536

set_option mp.autoProve false in
-- The exit status of a member whose trailer has been read: 0 when its CRC and length are those of
-- the bytes written, 2 when they are not.
public mp def verdict (want : &Trailer) (crc : UInt64) (size : UInt64)
    ensures result =
      if want.crc.toNat == (crc ^^^ 4294967295) % 4294967296 &&
          want.size.toNat == size % 4294967296 then 0 else 2 : UInt64 :=
  if want.crc == (crc ^^^ 4294967295) % 4294967296 && want.size == size % 4294967296 then 0 else 2

mp prove fieldFrom by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    simp only [fieldFrom.Post, fieldFromSpec, decide_eq_true_eq, bne_iff_ne, ne_eq,
      UInt64.le_iff_toNat_le, UInt64.toNat_and, UInt64.reduceToNat,
      ← UInt64.toNat_inj, UInt64.toNat_zero] at *
    grind

mp prove startMember by
  mp_vcgen
  all_goals try exact trivial
  all_goals simp_all [startMember.Post, start.Post, modeHeader, phaseHeader]

mp prove verdict by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    simp_all [verdict.Post, UInt64.toNat_xor, UInt64.toNat_mod,
      ← UInt64.toNat_inj, UInt64.reduceToNat]

mp prove readTrailer by
  mp_vcgen
  all_goals try (
    fail_if_success unfold readTrailer.Post
    first
      | exact True.intro
      | exact absurd True.intro ‹¬True›
      | exact slice_start_bounds _ c
      | (simpa only [Window.start_lo, Window.start_hi, Slice.toList_toVector,
          Vector.length_toList, Slice.len, sizeMax] using c.inside)
      | (refine (?_ :
            (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ _ ∧ (_ : Nat) ≤ 2 ^ 32 - 1)
         first
           | (refine window_list_bounds c.start (slice_list_of_ite ?_) ?_
              · assumption
              · have := c.inside
                rw [Window.start_hi]
                exact Nat.le_trans this.2.2.1 (by simpa [Slice.len] using this.2.2.2.1))
           | (refine window_pack_bounds _ (slice_list_of_ite ?_)
              assumption)
           | (refine window_slice_inside _ (slice_list_of_ite ?_)
              assumption)
           | exact window_repack_bounds ‹_›
           | exact window_inside_step c _ (window_lo_hi_of_eq ‹_›))
      | (try clear h_take
         simp only [readTrailer.Pre, BitBuf.take.Pre,
           Slice.toList_toVector, UInt64.reduceToNat] at *
         first
           | exact trivial
           | omega))
  mp_case post =>
    unfold readTrailer.Post
    try simp only [BitBuf.take.Post, UInt64.reduceToNat] at h_take h_take_2
    exact trailerPost_of h_align (tookAt_of h_take.2 (slice_list_of_ite ‹_›) ‹_› ‹_›)
      (by
        dsimp
        omega)
      (tookAt_of h_take_2.2 (slice_list_of_ite ‹_›) ‹_› ‹_›)
      (by
        dsimp
        omega)

mp prove headerByte by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try simp only [fieldFrom.Post, UInt64.reduceToNat] at *
    try simp only [headerByte.Post, HeaderBytePost, headerByteSpec, UInt64.ofNat_toNat]
    try intro _ _
    try simp_all [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  all_goals
    try (
      intro _
      exfalso
      omega)
  all_goals try omega
  all_goals
    apply UInt64.toNat_inj.mp
    have hlt (s : Nat) : fieldFromSpec h.flg.toNat s < 2 ^ 64 := by
      have := (fieldFromSpec_bounds h.flg.toNat s).1
      omega
    rw [UInt64.toNat_ofNat_of_lt' (hlt _)]
    exact h_fieldFrom

mp prove crcRange by
  mp_vcgen
  all_goals try exact trivial
  all_goals
    try
      simp only [crc32.Pre, crcTab.make.Post, Slice.len, sizeMax_eq] at *
      refine ⟨h_make, ?_⟩
  all_goals
    try
      simp only [crcRange.Post, crc32.Post, WindowSlice] at *
      intro ⟨_, _, _⟩
  all_goals
    try
      rename_i hsp
      split at hsp
  all_goals
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat,
      Scalar.toNat_u64, sizeMax_eq] at *
    try simp_all [Vector.length_toList]
    try
      have hlo_hi : lo ≤ hi := UInt64.le_iff_toNat_le.mpr (by omega)
      rw [UInt64.toNat_sub_of_le _ _ hlo_hi] at *
    try omega
  case post.else.else.else =>
    rename_i hwin _ _ _ _
    by_cases hfull : lo.toNat = 0 ∧ hi.toNat - lo.toNat = 98304
    · rw [if_pos hfull] at hwin
      rw [hwin, hfull.2, hfull.1, List.drop_zero,
        List.take_of_length_le (by simp [Vector.length_toList])]
    · rw [if_neg hfull] at hwin
      rw [hwin]

mp prove compact by
  intro src p
  vcgen [compact, compact.Pre, compact.Post] invariants
    · fun _ _ _ => False
    · fun pref _ (s : Option Empty × Arr UInt8 65536) =>
        ∀ j, s.2[j]? =
          if j < min pref.length (p.inLen.toNat - p.inPos.toNat) then
            src[p.inPos.toNat + j]?
          else src[j]?
  all_goals try exact trivial
  all_goals
    try simp only [compact.Pre, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat, Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq,
      Millipede.length_range_usize, List.length_nil] at *
  all_goals try exact absurd True.intro ‹¬True›
  all_goals try exact False.elim ‹False›
  all_goals try (
    intro hle
    exfalso
    omega)
  all_goals try omega
  all_goals try (
    have := Millipede.Range.split_usize ‹_›
    omega)
  all_goals try (
    simp
    done)
  · rename_i hb
    intro ⟨_, _hlen⟩
    have hmin : min 65536 (p.inLen.toNat - p.inPos.toNat) = p.inLen.toNat - p.inPos.toNat := by
      omega
    refine ⟨?_, ?_, by simp, by simp, by simp, by simp⟩
    · have hshift := inBufSlice_eq_of_shift (src0 := src)
        (base := p.inPos.toNat) (len := p.inLen.toNat - p.inPos.toNat) (by omega) (fun i hi => by
          have := hb i
          rw [hmin, if_pos hi, Vector.getElem?_eq_getElem (by omega),
            Vector.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this)
      rw [Nat.add_sub_of_le (by omega)] at hshift
      simpa [Nat.mod_eq_of_lt (by omega : p.inLen.toNat - p.inPos.toNat < 2 ^ 64)] using hshift
    · simp [Nat.mod_eq_of_lt (by omega : p.inLen.toNat - p.inPos.toNat < 2 ^ 64)]
  · rename_i pref _ _ _ _ _ _hb _ _ _ _ _
    have hsp := Millipede.Range.split_usize ‹_›
    rcases hsp with ⟨rfl, _⟩
    have hmin1 : min 65536 (p.inLen.toNat - p.inPos.toNat) = p.inLen.toNat - p.inPos.toNat := by
      omega
    have hmin0 : min pref.length (p.inLen.toNat - p.inPos.toNat) =
        p.inLen.toNat - p.inPos.toNat := by omega
    simpa only [hmin1, hmin0] using _hb
  · rename_i pref _ _ _ _ _ hb _ _ _ _ _ _ _ _
    have hsp := Millipede.Range.split_usize ‹_›
    rcases hsp with ⟨rfl, _⟩
    intro j
    simp only [List.length_append, List.length_singleton]
    have hm1 : min (pref.length + 1) (p.inLen.toNat - p.inPos.toNat) = pref.length + 1 := by
      omega
    have hm0 : min pref.length (p.inLen.toNat - p.inPos.toNat) = pref.length := by omega
    rw [Vector.getElem?_set]
    by_cases heq : pref.length = j
    · rw [if_pos heq]
      subst heq
      have hmv := hb (p.inPos.toNat + pref.length)
      rw [hm0, if_neg (by omega)] at hmv
      rw [hm1, if_pos (by omega)]
      rw [Vector.getElem?_eq_getElem (by omega)] at hmv
      exact hmv
    · rw [if_neg heq]
      have hmv := hb j
      rw [hm0] at hmv
      rw [hm1]
      by_cases hlt : j < pref.length
      · rw [if_pos hlt] at hmv
        rw [if_pos (by omega)]
        exact hmv
      · rw [if_neg hlt] at hmv
        rw [if_neg (by omega)]
        exact hmv

mp prove slide by
  intro win p
  vcgen [slide, slide.Pre, slide.Post] invariants
    · fun pref _ (s : Option Empty × Arr UInt8 98304) =>
        ∀ j, s.2[j]? =
          if j < pref.length then win[p.outPos.toNat - 32768 + j]? else win[j]?
  all_goals try exact trivial
  all_goals
    simp only [slide.Pre, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_ofNat, Scalar.toNat_u64, Scalar.toNat_usize, Scalar.bound_u64,
      Scalar.bound_usize, sizeMax_eq, Millipede.length_range_usize, List.length_nil] at *
  all_goals try (
    intro hle
    exfalso
    omega)
  all_goals try omega
  all_goals try (
    have := Millipede.Range.split_usize ‹_›
    omega)
  all_goals try (
    simp
    done)
  · rename_i hb _
    intro _ hist hw
    refine ⟨windowMatches_of_slide hw ‹_› (by omega) ?_, ?_, ?_, rfl, rfl, rfl⟩
    · intro j hj
      have := hb j
      rw [if_pos hj, Vector.getElem?_eq_getElem (by omega),
        Vector.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    · dsimp only
      decide
    · dsimp only
      decide
  · rename_i pref _ _ _ _ _ hb _ _ _ _ _ _ _ _
    have hsp := Millipede.Range.split_usize ‹_›
    rcases hsp with ⟨rfl, _⟩
    intro j
    simp only [List.length_append, List.length_singleton]
    rw [Vector.getElem?_set]
    by_cases heq : pref.length = j
    · rw [if_pos heq]
      subst heq
      have hmv := hb (p.outPos.toNat - 32768 + pref.length)
      rw [if_neg (by omega)] at hmv
      rw [if_pos (by omega)]
      rw [Vector.getElem?_eq_getElem (by omega)] at hmv
      exact hmv
    · rw [if_neg heq]
      have hmv := hb j
      by_cases hlt : j < pref.length
      · rw [if_pos hlt] at hmv
        rw [if_pos (by omega)]
        exact hmv
      · rw [if_neg hlt] at hmv
        rw [if_neg (by omega)]
        exact hmv
  · intro _ hist hw
    refine ⟨hw,
      (by
        dsimp only
        omega),
      ?_, by simp, by simp, by simp⟩
    simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : p.outPos.toNat + 65536 < 2 ^ 64)]

private theorem inflateStepPost_of {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {blk blk' : Block} {k k' : Codes} {win win' : Arr UInt8 98304}
    {out res : Nat}
    (hi : InflateStepPost d' w b blk k win out res a b' blk' k' win')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    InflateStepPost d c b blk k win out res c' b' blk' k' win' := by
  rw [InflateStepPost] at hi ⊢
  have hrest₀ : Window.rest d' w = Window.rest d c := by
    simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by
    simp only [Window.rest, hd, hc.1, hc.2]
  intro p hp hs
  obtain ⟨p', hs', hci, hst, hev, hmeas, hext⟩ := hi p hp hs
  rw [hrest₀, hrest₁] at hev hmeas hext
  exact ⟨p', hs', by rw [hc.2, hci, hw.2], hst, hev, hmeas, hext⟩

private theorem trailerPost_of_slice {d d' : Slice UInt8} {c : Window 0 d.len}
    {w : Window 0 d'.len} {a : Window w.lo w.hi} {c' : Window c.lo c.hi}
    {b b' : BitBuf} {crc size : Nat}
    (ht : TrailerPost d' w b crc size a b')
    (hd : d'.toList = d.toList) (hw : w.lo = c.lo ∧ w.hi = c.hi)
    (hc : c'.lo = a.lo ∧ c'.hi = a.hi) :
    TrailerPost d c b crc size c' b' := by
  have hrest₀ : Window.rest d' w = Window.rest d c := by
    simp only [Window.rest, hd, hw.1, hw.2]
  have hrest₁ : Window.rest d' a = Window.rest d c' := by
    simp only [Window.rest, hd, hc.1, hc.2]
  simpa only [TrailerPost, hrest₀, hrest₁, hc.2, hw.2] using ht

private theorem memberStateInv_with_inPos {st : GzSnap} {inPos : UInt64}
    {win : Arr UInt8 98304} {p : Phase} (h : MemberStateInv st win p) :
    MemberStateInv { st with inPos := inPos } win p := h

private theorem evalFromState_with_inPos {st : GzSnap} {inPos : UInt64}
    {p : Phase} {bits : List Bool} :
    evalFromState { st with inPos := inPos } p bits = evalFromState st p bits := by
  cases st
  rfl

private theorem readMember_budget_stop {d : Slice UInt8} {src : Arr UInt8 65536} {st0 : GzSnap}
    {p0 : Phase} {pref suff : List Nat} {cur out : Nat} {c : Window 0 d.len}
    {st : GzSnap} {win : Arr UInt8 98304}
    (hinv : ReadMemberLoopInv d src st0 p0 pref (cur :: suff) out c st win)
    (hge : (st0.inLen.toNat - st0.inPos.toNat) * 16 + 256 ≤ pref.length) :
    ReadMemberLoopInv d src st0 p0 pref [] out c st win := by
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  rcases hstop with hs | ⟨_, hm⟩
  · exact ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0, houtl, hout,
      hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, Or.inl hs⟩
  · exfalso
    have hle := readMemberMeasure_le (phase := st0.phase) (p := p0) (bits := unseenBits src st0)
    have hlen : (unseenBits src st0).length =
        st0.z.bits.count.toNat + 8 * (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length :=
      BitBuf.length_stream _ _
    have hslen : (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length =
        st0.inLen.toNat - st0.inPos.toNat := by
      simp [inBufSlice, List.length_take, List.length_drop, Vector.length_toList]
      omega
    have hcnt := hbwf0.1
    omega

private theorem readMember_post_exit {d : Slice UInt8} {src : Arr UInt8 65536}
    {st0 st_loop : GzSnap} {win1 : Arr UInt8 98304} {p0 : Phase} {pref : List Nat} {out : Nat}
    {c : Window 0 d.len} {inPos1 : UInt64}
    (hinv : ReadMemberLoopInv d src st0 p0 pref [] out c st_loop win1)
    (hin1 : inPos1.toNat = c.lo) (hout1 : st_loop.outPos.toNat = out)
    (_hlim0 : st0.limit.toNat ≤ 98304) :
    ∃ p1 : Phase, ReadMemberPostOf st0 { st_loop with inPos := inPos1 } src win1 p0 p1 := by
  rcases hinv with ⟨hd, _, _, _, hchi, hclo, hlohi, _, hinl, heof, hlim, hout0, houtl, _, _, p1,
    hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  have hstop' :
      ReadMemberStopped st0.eof (Window.rest d c).length st_loop.phase out st0.limit.toNat := by
    rcases hstop with hs | ⟨hne, _⟩
    · exact hs
    · exact absurd rfl hne
  have hrest : Window.rest d c = inBufSlice src inPos1.toNat st_loop.inLen.toNat := by
    simp only [Window.rest, hd, hchi, hin1, hinl, inBufSlice]
  refine ⟨p1, heof, hinl, hlim, ?_, ?_, ?_, ?_, memberStateInv_with_inPos hminv, ?_, ?_, herrN,
    ?_, herrE, fun hp hh => ?_, fun hz hne => ?_⟩
  · rw [hin1, hinl, ← hchi]
    exact hlohi
  · rw [hin1]
    exact hclo
  · rw [hout1]
    exact hout0
  · rw [hout1, congrArg UInt64.toNat hlim]
    exact houtl
  · exact fun hne => hout1 ▸ hstep hne
  · simpa [hrest, hout1, hlim] using hstop'
  · intro hne tail
    have heq := hcont hne tail
    have hev : evalFromState { st_loop with inPos := inPos1 } p1
        (BitBuf.stream (inBufSlice src inPos1.toNat st_loop.inLen.toNat) st_loop.z.bits ++
          Spec.bitsOf tail) =
        evalFromState st_loop p1
          (BitBuf.stream (inBufSlice src inPos1.toNat st_loop.inLen.toNat) st_loop.z.bits ++
            Spec.bitsOf tail) :=
      evalFromState_with_inPos
    simpa [unseenBits, hrest, hev] using heq
  · rcases hs0 hp hh with ⟨hc, hz, hp0, hh0⟩
    exact ⟨UInt64.toNat_inj.mp (by rw [hin1, hc]), hz, hp0, hh0⟩
  · rcases hznil hz hne with ⟨hp, hs, hnil⟩
    exact ⟨hp, hs, by simpa [unseenBits, hrest] using hnil⟩

private theorem readMemberLoop_break_any {d : Slice UInt8} {src : Arr UInt8 65536}
    {st0 : GzSnap} {p0 : Phase} {pref suff pref' : List Nat} {out : Nat}
    {c : Window 0 d.len} {st : GzSnap} {win : Arr UInt8 98304}
    (hinv : ReadMemberLoopInv d src st0 p0 pref suff out c st win)
    (hstop : ReadMemberStopped st0.eof (Window.rest d c).length st.phase out st0.limit.toNat) :
    ReadMemberLoopInv d src st0 p0 pref' [] out c st win := by
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, _⟩
  exact ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0, houtl, hout,
    hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, Or.inl hstop⟩

private theorem readMember_budget_stop_any {d : Slice UInt8} {src : Arr UInt8 65536}
    {st0 : GzSnap} {p0 : Phase} {pref suff pref' : List Nat} {cur out : Nat}
    {c : Window 0 d.len} {st : GzSnap} {win : Arr UInt8 98304}
    (hinv : ReadMemberLoopInv d src st0 p0 pref (cur :: suff) out c st win)
    (hge : (st0.inLen.toNat - st0.inPos.toNat) * 16 + 256 ≤ pref.length) :
    ReadMemberLoopInv d src st0 p0 pref' [] out c st win := by
  rcases hinv with ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0,
    houtl, hout, hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, hstop⟩
  rcases hstop with hs | ⟨_, hm⟩
  · exact ⟨hd, h65, hin0, hbwf0, hchi, hclo, hlohi, hinp, hinl, heof, hlim, hout0, houtl, hout,
      hple4, p, hminv, hstep, herrN, hcont, herrE, hs0, hznil, Or.inl hs⟩
  · exfalso
    have hle := readMemberMeasure_le (phase := st0.phase) (p := p0) (bits := unseenBits src st0)
    have hlen : (unseenBits src st0).length =
        st0.z.bits.count.toNat + 8 * (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length :=
      BitBuf.length_stream _ _
    have hslen : (inBufSlice src st0.inPos.toNat st0.inLen.toNat).length =
        st0.inLen.toNat - st0.inPos.toNat := by
      simp [inBufSlice, List.length_take, List.length_drop, Vector.length_toList]
      omega
    have hcnt := hbwf0.1
    omega

private theorem window_of_src {d : Slice UInt8} {src : Arr UInt8 65536}
    {c : Window 0 65536} (hd : d.toList = src.toList) :
    0 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ d.toList.length ∧ d.toList.length ≤ sizeMax := by
  have := c.inside
  have hlen : d.toList.length = 65536 := by simp [hd]
  simp only [sizeMax_eq] at *
  omega

private theorem window_of_sub {n : Nat} {w0 : Window 0 65536} {w1 : Window 0 n}
    {w2 : Window w1.lo w1.hi} (h1 : w1.lo = w0.lo ∧ w1.hi = w0.hi) :
    0 ≤ w2.lo ∧ w2.lo ≤ w2.hi ∧ w2.hi ≤ 65536 ∧ 65536 ≤ sizeMax := by
  have := w0.inside
  have := w2.inside
  simp only [sizeMax_eq] at *
  omega

private theorem readMember_budget_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref suff pref' : List Nat} {cur out' budget : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    (hinv : readMemberInv g src win pref (cur :: suff) out' c' g' win')
    (hsplit : ({ lo := 0, hi := 1048832 } : Range usize).toList = pref ++ cur :: suff)
    (hcur : budget ≤ cur)
    (hbx : budget = (g.pos.inLen.toNat - g.pos.inPos.toNat) * 16 + 256) :
    readMemberInv g src win pref' [] out' c' g' win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hsp := Millipede.Range.split_usize hsplit
  rcases hsp with ⟨rfl, _⟩
  subst hbx
  exact readMember_budget_stop_any (hinv h65 hin0 hlim houtl hple2 p0 hminv) hcur

private theorem readMember_break_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref suff pref' : List Nat} {cur out' : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    (hinv : readMemberInv g src win pref (cur :: suff) out' c' g' win')
    (hbrk : 2 < g'.phase.toNat ∨ ((!g.pos.eof) = true ∧ c'.hi - c'.lo < 1024) ∨
      g.pos.limit.toNat < out' ∨ g.pos.limit.toNat - out' < 258) :
    readMemberInv g src win pref' [] out' c' g' win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  have hchi := hinv'.2.2.2.2.1
  dsimp only [Gunzip.snap] at hchi
  have hstop : ReadMemberStopped g.snap.eof
      (Window.rest (arr65536Slice src) (⟨c'.lo, c'.hi, by
        have := c'.inside
        simpa [arr65536Slice, Slice.len] using this⟩ :
          Window 0 (arr65536Slice src).len)).length
      g'.phase out' g.snap.limit.toNat := by
    simp only [ReadMemberStopped, Gunzip.snap, Window.rest, arr65536Slice]
    rcases hbrk with h | ⟨hne, hlt⟩ | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨hne, ?_⟩)
      simp only [Vector.length_toList, List.length_take, List.length_drop]
      omega
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inr h)
  exact readMemberLoop_break_any hinv' hstop

private theorem readMember_exit_rest_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref : List Nat} {out' : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    (hinv : readMemberInv g src win pref [] out' c' g' win')
    (hlt : g.pos.inLen.toNat < (UInt64.ofNat (c'.hi - c'.lo)).toNat) :
    readMember.Post g src win PUnit.unit
      { phase := 4, head := g'.head, z := g'.z, pos := g'.pos, want := g'.want } win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  have hchi := hinv'.2.2.2.2.1
  dsimp only [Gunzip.snap] at hchi
  have := c'.inside
  rw [UInt64.toNat_ofNat_of_lt' (by omega : c'.hi - c'.lo < 2 ^ 64)] at hlt
  omega

private theorem readMember_exit_out_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref : List Nat} {out' : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    (hinv : readMemberInv g src win pref [] out' c' g' win')
    (hlt : 98304 < out') :
    readMember.Post g src win PUnit.unit
      { phase := 4, head := g'.head, z := g'.z, pos := g'.pos, want := g'.want } win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  have hout_lim := hinv'.2.2.2.2.2.2.2.2.2.2.2.2.1
  omega

private theorem readMember_exit_ok_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref : List Nat} {out' : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    (hinv : readMemberInv g src win pref [] out' c' g' win')
    (hrest_le : (UInt64.ofNat (c'.hi - c'.lo)).toNat ≤ g.pos.inLen.toNat)
    (hout_le : out' ≤ 98304) :
    readMember.Post g src win PUnit.unit
      ⟨g'.phase, g'.head, g'.z,
        ⟨g.pos.inLen - UInt64.ofNat (c'.hi - c'.lo), g'.pos.inLen,
          g'.pos.eof, UInt64.ofNat out', g'.pos.limit⟩,
        g'.want⟩ win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  have hchi := hinv'.2.2.2.2.1
  have hlohi := hinv'.2.2.2.2.2.2.1
  dsimp only [Gunzip.snap] at hchi hlohi
  have := c'.inside
  have hsub : (g.pos.inLen - UInt64.ofNat (c'.hi - c'.lo)).toNat = c'.lo := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hrest_le),
      UInt64.toNat_ofNat_of_lt' (by omega : c'.hi - c'.lo < 2 ^ 64)]
    omega
  have hout_eq : (UInt64.ofNat out').toNat = out' :=
    UInt64.toNat_ofNat_of_lt' (by omega : out' < 2 ^ 64)
  exact readMember_post_exit hinv' hsub (by simp [hout_eq]) hlim

private theorem readMember_step_not_stopped {g : Gunzip} {src : Arr UInt8 65536}
    {pref suff : List Nat} {cur out' budget : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    {p0 : Phase}
    (hinv' : ReadMemberLoopInv (arr65536Slice src) src g.snap p0 pref (cur :: suff) out'
      ⟨c'.lo, c'.hi, by
        have := c'.inside
        simpa [arr65536Slice, Slice.len] using this⟩
      { g'.snap with outPos := UInt64.ofNat out' } win')
    (hspl : ({ lo := 0, hi := 1048832 } : Range usize).toList = pref ++ cur :: suff)
    (hnb : ¬budget ≤ cur)
    (hbx : budget = (g.pos.inLen.toNat - g.pos.inPos.toNat) * 16 + 256)
    (hle2 : ¬2 < g'.phase.toNat)
    (hn1024 : (!g.pos.eof) = true → ¬c'.hi - c'.lo < 1024)
    (hlim_sub : ¬g.pos.limit.toNat - out' < 258) :
    (suff = [] → pref.length + 1 = (g.snap.inLen.toNat - g.snap.inPos.toNat) * 16 + 256) ∧
    ¬ ReadMemberStopped g.snap.eof
      (Window.rest (arr65536Slice src) (⟨c'.lo, c'.hi, by
        have := c'.inside
        simpa [arr65536Slice, Slice.len] using this⟩ :
          Window 0 (arr65536Slice src).len)).length
      g'.phase out' g.snap.limit.toNat := by
  subst hbx
  have hsp := Millipede.Range.split_usize hspl
  have hlen := congrArg List.length hspl
  have h65 := hinv'.2.1
  have hchi := hinv'.2.2.2.2.1
  dsimp only [Gunzip.snap] at h65 hchi
  have := c'.inside
  refine ⟨fun hnil => ?_, ?_⟩
  · rw [hnil] at hlen
    simp only [List.length_nil, List.length_append, List.length_cons,
      Millipede.length_range_usize] at hlen
    rcases hsp with ⟨rfl, _⟩
    change _ = (g.pos.inLen.toNat - g.pos.inPos.toNat) * 16 + 256
    omega
  · rintro (h | ⟨hne, hlt⟩ | hlt)
    · exact absurd h hle2
    · have hne' : (!g.pos.eof) = true := hne
      have hnot := hn1024 hne'
      simp only [Window.rest, arr65536Slice, Vector.length_toList,
        List.length_take, List.length_drop] at hlt
      omega
    · exact absurd hlt hlim_sub

private theorem readMember_header_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref suff : List Nat} {cur out' budget : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    {d' : Slice UInt8} {w0 : Window 0 d'.len} {xv : UInt64} {a2 : Window w0.lo w0.hi}
    {b1 : BitBuf} {w : Window 0 65536} {ok : Bool} {bh : GzHeader} {ph : UInt64}
    (hinv : readMemberInv g src win pref (cur :: suff) out' c' g' win')
    (htake : BitBuf.take.Post d' w0 g'.z.bits 8 xv a2 b1)
    (hhb : headerByte.Post g'.head xv ok bh)
    (hd : d'.toList = src.toList)
    (hw0 : w0.lo = c'.lo ∧ w0.hi = c'.hi)
    (hw : w.lo = a2.lo ∧ w.hi = a2.hi)
    (hspl : ({ lo := 0, hi := 1048832 } : Range usize).toList = pref ++ cur :: suff)
    (hnb : ¬budget ≤ cur)
    (hbx : budget = (g.pos.inLen.toNat - g.pos.inPos.toNat) * 16 + 256)
    (hle2 : ¬2 < g'.phase.toNat)
    (hn1024 : (!g.pos.eof) = true → ¬c'.hi - c'.lo < 1024)
    (hlim_sub : ¬g.pos.limit.toNat - out' < 258)
    (hph0 : g'.phase.toNat = 0)
    (hph : ph = if !b1.ok then gPhaseError else if !ok then gPhaseError
      else if bh.state == 17 then gPhaseData else gPhaseHeader) :
    readMemberInv g src win (pref ++ [cur]) suff out' w
      { phase := ph, head := bh, z := { block := g'.z.block, bits := b1, codes := g'.z.codes },
        pos := g'.pos, want := g'.want } win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  obtain ⟨hsuff, hnot⟩ :=
    readMember_step_not_stopped hinv' hspl hnb hbx hle2 hn1024 hlim_sub
  dsimp only [BitBuf.take.Post] at htake
  simp only [headerByte.Post, UInt64.ofNat_toNat] at hhb
  let c0 : Window 0 (arr65536Slice src).len := ⟨c'.lo, c'.hi, by
    have := c'.inside
    simpa [arr65536Slice, Slice.len] using this⟩
  let c1 : Window c0.lo c0.hi := ⟨w.lo, w.hi, by
    have := c'.inside
    have := w0.inside
    have := a2.inside
    have := w.inside
    dsimp only [c0]
    exact ⟨by omega, by omega, by omega, by omega⟩⟩
  have hd' : d'.toList = (arr65536Slice src).toList := by
    simpa [arr65536Slice] using hd
  have ht := tookAt_of (c := c0) (c' := c1) htake.2 hd' hw0 hw
  rw [show UInt64.toNat 8 = 8 from rfl] at ht
  have hgph : g'.phase = gPhaseHeader := UInt64.toNat_inj.mp (by simpa [gPhaseHeader] using hph0)
  have hst := readMemberStep_header hinv' hnot hgph ht htake.1 hhb hsuff
  subst hph
  exact hst

private theorem readMember_data_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref suff : List Nat} {cur out' out1 budget : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' win1 : Arr UInt8 98304}
    {d' : Slice UInt8} {w0 : Window 0 d'.len} {a4 : Window w0.lo w0.hi}
    {b1 : BitBuf} {blk1 : Block} {k1 : Codes} {w : Window 0 65536} {ph : UInt64}
    (hinv : readMemberInv g src win pref (cur :: suff) out' c' g' win')
    (hinf : inflate.Post d' w0 g'.z.bits g'.z.block g'.z.codes win' out'
      g.pos.limit.toNat out1 a4 b1 blk1 k1 win1)
    (hd : d'.toList = src.toList)
    (hw0 : w0.lo = c'.lo ∧ w0.hi = c'.hi)
    (hw : w.lo = a4.lo ∧ w.hi = a4.hi)
    (hspl : ({ lo := 0, hi := 1048832 } : Range usize).toList = pref ++ cur :: suff)
    (hnb : ¬budget ≤ cur)
    (hbx : budget = (g.pos.inLen.toNat - g.pos.inPos.toNat) * 16 + 256)
    (hle2 : ¬2 < g'.phase.toNat)
    (hn1024 : (!g.pos.eof) = true → ¬c'.hi - c'.lo < 1024)
    (hlim_sub : ¬g.pos.limit.toNat - out' < 258)
    (hph1 : g'.phase.toNat = 1)
    (hph : ph = if !b1.ok then gPhaseError else if blk1.mode == modeEnd then gPhaseTrailer
      else if blk1.mode == modeError then gPhaseError else gPhaseData) :
    readMemberInv g src win (pref ++ [cur]) suff out1 w
      { phase := ph, head := g'.head, z := { block := blk1, bits := b1, codes := k1 },
        pos := g'.pos, want := g'.want } win1 := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  obtain ⟨hsuff, hnot⟩ :=
    readMember_step_not_stopped hinv' hspl hnb hbx hle2 hn1024 hlim_sub
  dsimp only [inflate.Post] at hinf
  let c0 : Window 0 (arr65536Slice src).len := ⟨c'.lo, c'.hi, by
    have := c'.inside
    simpa [arr65536Slice, Slice.len] using this⟩
  let c1 : Window c0.lo c0.hi := ⟨w.lo, w.hi, by
    have := c'.inside
    have := w0.inside
    have := a4.inside
    have := w.inside
    dsimp only [c0]
    exact ⟨by omega, by omega, by omega, by omega⟩⟩
  have his := inflateStepPost_of (c := c0) (c' := c1) hinf.2.2 hd hw0 hw
  have hgph : g'.phase = gPhaseData := UInt64.toNat_inj.mp (by simpa [gPhaseData] using hph1)
  have hst := readMemberStep_data hinv' hnot hgph hinf.2.1 hinf.1 his hsuff
  subst hph
  exact hst

private theorem readMember_trailer_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {pref suff : List Nat} {cur out' budget : Nat}
    {c' : Window 0 65536} {g' : Gunzip} {win' : Arr UInt8 98304}
    {d' : Slice UInt8} {w0 : Window 0 d'.len} {a2 : Window w0.lo w0.hi}
    {b1 : BitBuf} {wnt1 : Trailer} {w : Window 0 65536} {ph : UInt64}
    (hinv : readMemberInv g src win pref (cur :: suff) out' c' g' win')
    (hrt : readTrailer.Post d' w0 g'.z.bits g'.want PUnit.unit a2 b1 wnt1)
    (hd : d'.toList = src.toList)
    (hw0 : w0.lo = c'.lo ∧ w0.hi = c'.hi)
    (hw : w.lo = a2.lo ∧ w.hi = a2.hi)
    (hspl : ({ lo := 0, hi := 1048832 } : Range usize).toList = pref ++ cur :: suff)
    (hnb : ¬budget ≤ cur)
    (hbx : budget = (g.pos.inLen.toNat - g.pos.inPos.toNat) * 16 + 256)
    (hle2 : ¬2 < g'.phase.toNat)
    (hn1024 : (!g.pos.eof) = true → ¬c'.hi - c'.lo < 1024)
    (hlim_sub : ¬g.pos.limit.toNat - out' < 258)
    (hne0 : g'.phase.toNat ≠ 0) (hne1 : g'.phase.toNat ≠ 1)
    (hph : ph = if !b1.ok then gPhaseError else gPhaseCheck) :
    readMemberInv g src win (pref ++ [cur]) suff out' w
      { phase := ph, head := g'.head, z := { block := g'.z.block, bits := b1, codes := g'.z.codes },
        pos := g'.pos, want := wnt1 } win' := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  have hinv' := hinv h65 hin0 hlim houtl hple2 p0 hminv
  obtain ⟨hsuff, hnot⟩ :=
    readMember_step_not_stopped hinv' hspl hnb hbx hle2 hn1024 hlim_sub
  dsimp only [readTrailer.Post] at hrt
  let c0 : Window 0 (arr65536Slice src).len := ⟨c'.lo, c'.hi, by
    have := c'.inside
    simpa [arr65536Slice, Slice.len] using this⟩
  let c1 : Window c0.lo c0.hi := ⟨w.lo, w.hi, by
    have := c'.inside
    have := w0.inside
    have := a2.inside
    have := w.inside
    dsimp only [c0]
    exact ⟨by omega, by omega, by omega, by omega⟩⟩
  have htp := trailerPost_of_slice (c := c0) (c' := c1) hrt hd hw0 hw
  have hgph : g'.phase = gPhaseTrailer := UInt64.toNat_inj.mp (by
    have : g'.phase.toNat ≤ 2 := by omega
    change g'.phase.toNat = 2
    omega)
  have hst := readMemberStep_trailer hinv' hnot hgph htp
  subst hph
  exact hst

private theorem readMember_entry_vc {g : Gunzip} {src : Arr UInt8 65536}
    {win : Arr UInt8 98304} {c : Window 0 65536}
    (hclo : c.lo = g.pos.inPos.toNat) (hchi : c.hi = g.pos.inLen.toNat) :
    readMemberInv g src win [] ({ lo := 0, hi := 1048832 } : Range usize).toList
      g.pos.outPos.toNat c g win := by
  intro h65 hin0 hlim houtl hple2 p0 hminv
  dsimp only [readMemberInv]
  rw [show ({ g.snap with outPos := UInt64.ofNat g.pos.outPos.toNat } : GzSnap) = g.snap by
    cases g
    simp [Gunzip.snap, UInt64.ofNat_toNat]]
  have hne : ({ lo := 0, hi := 1048832 } : Range usize).toList ≠ [] := by
    intro e
    have hlen := congrArg List.length e
    simp [Millipede.length_range_usize] at hlen
  exact readMember_init rfl h65 hin0 houtl (by simpa [Gunzip.snap] using hple2) hminv
    (by simpa [Gunzip.snap] using hclo) (by simpa [Gunzip.snap] using hchi) hne

mp prove readMember by
  intro g src win
  vcgen [readMember, readMember.Pre, readMember.Post]
  all_goals try exact trivial
  all_goals try exact absurd True.intro ‹¬True›
  all_goals
    simp only [readMember.Pre, readMember.Post, ReadMemberPost, decide_eq_true_eq,
      u64_beq_iff, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat, Scalar.toNat_u64,
      Scalar.toNat_usize, Scalar.bound_usize, sizeMax_eq, and_self, ↓reduceIte] at *
  all_goals try (
    intro h65 hin0 hlim houtl hple2
    dsimp only [Gunzip.snap] at h65 hin0 hlim houtl hple2
    exfalso
    omega)
  all_goals try omega
  all_goals try (
    have hci := ‹Window 0 65536›.inside
    omega)
  all_goals try exact window_of_src (by assumption)
  all_goals try exact window_of_sub (by assumption)
  all_goals try (
    simp only [BitBuf.take.Pre, UInt64.reduceToNat]
    first
      | exact True.intro
      | decide)
  all_goals try (
    simp only [inflate.Pre]
    exact ⟨by omega, by omega, by omega, by omega⟩)
  all_goals
    first
      | (apply readMember_entry_vc
         · omega
         · omega)
      | (apply readMember_budget_vc
         · assumption
         · assumption
         · assumption
         · apply congrArg (fun k => k * 16 + 256)
           omega)
      | (apply readMember_break_vc
         · assumption
         · first
             | exact Or.inl ‹_›
             | exact Or.inr (Or.inl ⟨‹_›, ‹_›⟩)
             | exact Or.inr (Or.inr (Or.inl ‹_›))
             | exact Or.inr (Or.inr (Or.inr ‹_›)))
      | (apply readMember_exit_rest_vc
         · assumption
         · assumption)
      | (apply readMember_exit_out_vc
         · assumption
         · assumption)
      | (apply readMember_exit_ok_vc
         · assumption
         · omega
         · omega)
      | (apply readMember_trailer_vc
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · apply congrArg (fun k => k * 16 + 256)
           omega
         · omega
         · first
             | (intro _
                assumption)
             | (intro hne
                exact absurd hne (by assumption))
         · omega
         · omega
         · omega
         · dsimp only [gPhaseError, gPhaseCheck]
           repeat split
           all_goals first
             | contradiction
             | rfl)
      | (apply readMember_header_vc
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · apply congrArg (fun k => k * 16 + 256)
           omega
         · omega
         · first
             | (intro _
                assumption)
             | (intro hne
                exact absurd hne (by assumption))
         · omega
         · omega
         · dsimp only [gPhaseError, gPhaseData, gPhaseHeader]
           split
           all_goals try split
           all_goals try split
           all_goals try simp only [decide_eq_true_eq, u64_beq_iff, UInt64.reduceToNat] at *
           all_goals first
             | contradiction
             | rfl
             | (exfalso
                omega)
             | (apply UInt64.toNat_inj.mp
                try simp only [UInt64.reduceToNat]
                omega))
      | (apply readMember_data_vc
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · assumption
         · apply congrArg (fun k => k * 16 + 256)
           omega
         · omega
         · first
             | (intro _
                assumption)
             | (intro hne
                exact absurd hne (by assumption))
         · omega
         · omega
         · dsimp only [gPhaseError, gPhaseTrailer, gPhaseData, modeEnd, modeError]
           try simp only [decide_eq_true_eq, u64_beq_iff, UInt64.reduceToNat] at *
           repeat first
             | rw [if_pos (by first | assumption | omega)]
             | rw [if_neg (by first | assumption | omega)]
           all_goals first
             | rfl
             | (apply UInt64.toNat_inj.mp
                try simp only [UInt64.reduceToNat]
                omega))

end Millipede.Examples.Deflate

mp unit
