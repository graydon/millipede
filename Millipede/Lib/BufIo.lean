module

public import Millipede.Lib.Io

/-!
# Reusable buffered byte-stream and descriptor I/O

Slice-backed reader state (`RxState` and `TxState`) and 4096-byte descriptor buffers (`BufReader`
and `BufWriter`) built over `Millipede.Lib.Io`.
-/

set_option experimental.vcgen true
set_option mp.targets "x86_64-linux aarch64-linux riscv64-linux arm64-macos x86_64-windows"

namespace Millipede.Lib.BufIo

open Millipede.Lib.Sys Millipede.Lib.Io

/-- Fixed capacity of the descriptor buffers, in bytes. -/
public abbrev bufCap : Nat :=
  4096

/-- Reader and stream status over a readable byte slice. This is data. -/
public structure RxState where
  /-- next unread byte index -/
  pos : UInt64
  /-- number of valid filled bytes -/
  len : UInt64
  /-- whether the underlying source has hit end-of-file -/
  eof : Bool
  /-- zero while healthy, or negated errno after failure -/
  err : Int64
  deriving Data

/-- Well-formedness predicate for `RxState` over a slice of length `cap`. -/
public abbrev RxState.Valid (s : RxState) (cap : Nat) : Prop :=
  s.pos.toNat ≤ s.len.toNat ∧ s.len.toNat ≤ cap

/-- Stream status flags (`eof` and `err`) are unchanged between `s` and `s'`. -/
public abbrev RxState.SameStatus (s s' : RxState) : Prop :=
  s'.eof = s.eof ∧ s'.err = s.err

/-- Stream status flags indicate a healthy open stream (`eof = false` and `err = 0`). -/
public abbrev RxState.Healthy (s : RxState) : Prop :=
  s.eof = false ∧ s.err = 0

/-- `s'` is the compacted state of `s` over a buffer of length `cap`: valid, reset to offset `0`,
length reduced by `s.pos`, with unchanged stream status. -/
public abbrev RxState.Compacted (s s' : RxState) (cap : Nat) : Prop :=
  RxState.Valid s' cap ∧
    s'.pos.toNat = 0 ∧ s'.len.toNat = s.len.toNat - s.pos.toNat ∧ RxState.SameStatus s s'

/-- `s` is a freshly initialized empty `RxState` over capacity `cap`. -/
public abbrev RxState.Empty (s : RxState) (cap : Nat) : Prop :=
  RxState.Valid s cap ∧ s.pos.toNat = 0 ∧ s.len.toNat = 0 ∧ RxState.Healthy s

/-- Unread byte list held in `buf` between `s.pos` and `s.len`. -/
@[expose]
public def RxState.unread (s : RxState) (buf : List UInt8) : List UInt8 :=
  (buf.take s.len.toNat).drop s.pos.toNat

/-- Reader and error status over a writable byte slice. This is data. -/
public structure TxState where
  /-- number of staged bytes waiting at offset 0 -/
  len : UInt64
  /-- zero while healthy, or negated errno after flush failure -/
  err : Int64
  deriving Data

/-- Well-formedness predicate for `TxState` over a slice of length `cap`. -/
public abbrev TxState.Valid (s : TxState) (cap : Nat) : Prop :=
  s.len.toNat ≤ cap

/-- Buffered reader pairing a descriptor with a 4096-byte array. This is data. -/
public structure BufReader where
  /-- file descriptor or socket -/
  fd : UInt64
  /-- reader state over `buf` -/
  rx : RxState
  /-- fixed 4096-byte staging array -/
  buf : Arr UInt8 bufCap
  deriving Data

/-- Buffered writer pairing a descriptor with a 4096-byte array. This is data. -/
public structure BufWriter where
  /-- file descriptor or socket -/
  fd : UInt64
  /-- reader state over `buf` -/
  tx : TxState
  /-- fixed 4096-byte staging array -/
  buf : Arr UInt8 bufCap
  deriving Data

private theorem take_compact {src dst : List UInt8} {pos len : Nat} (hlen : len ≤ src.length)
    (hdst : len - pos ≤ dst.length) (hcopy : ∀ j, j < len - pos → dst[j]? = src[pos + j]?) :
    dst.take (len - pos) = (src.take len).drop pos := by
  apply List.ext_getElem (by simp [Nat.min_eq_left hdst, Nat.min_eq_left hlen])
  intro i h1 _
  simp only [List.length_take, Nat.min_eq_left hdst] at h1
  have hq := hcopy i h1
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hq
  simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hq

/- Shift bytes in `buf[pos..<len]` down to `buf[0..<len - pos]`. -/
set_option mp.autoProve false in
public mp def compactSlice (buf : &mut [UInt8]) (pos : usize) (len : usize) requires
  pos ≤ len ∧ len ≤ buf.len ensures
  buf'.toList.length = buf.len ∧ (∀ j, j < len - pos → buf'.toList[j]? = buf.toList[pos + j]?) :
  Unit := do
  if pos == 0 || pos == len then
    return ()
  let rem := len - pos
  for i in 0...<min rem sizeMax
      invariant pref _ =>
      buf'.toList.length = buf.len ∧
        (∀ j, j < min pref.length rem → buf'.toList[j]? = buf.toList[pos + j]?) ∧
        (∀ j, min pref.length rem ≤ j → j < rem → buf'.toList[pos + j]? = buf.toList[pos + j]?) do
    buf[i] := buf[pos + i]

mp prove compactSlice by
  mp_vcgen
  mp_case obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [compactSlice.Pre, Slice.len, Range.toList, sizeMax_eq] <;> omega
  mp_case loop_step =>
    have := Range.split_usize hsplit
    simp only [compactSlice.Pre, Slice.len, Range.toList, Vector.toList_set, List.getElem?_set] at *
    all_goals try refine ⟨?_, ?_, ?_⟩
    all_goals
      try
        intro j hj
        try intro hj2
    all_goals try (by_cases hij : i = j <;> simp_all [Vector.getElem_toList] <;> grind)
    all_goals try (split <;> simp_all [List.getElem?_eq_getElem, Vector.getElem_toList] <;> omega)
    all_goals grind
  mp_case loop_exit => simp_all [Range.toList, compactSlice.Post]
  mp_case post => by_cases hp : pos = 0 <;> simp_all [compactSlice.Post]
  all_goals simp_all [compactSlice.Pre] <;> grind

/- Copy all bytes of `src` into `dst` starting at `off`. -/
set_option mp.autoProve false in
public mp def copySlice (dst : &mut [UInt8]) (off : usize) (src : &[UInt8]) requires
  off + src.len ≤ dst.len ensures
  dst'.toList.length = dst.len ∧
    (∀ j, j < off → dst'.toList[j]? = dst.toList[j]?) ∧
    (∀ j, j < src.len → dst'.toList[off + j]? = src.toList[j]?) :
  Unit := do
  let mut i : usize := 0
  for _ in src
      invariant pref _ =>
      dst'.toList.length = dst.len ∧
        i' = pref.length ∧
        i' ≤ src.len ∧
        (∀ j, j < off → dst'.toList[j]? = dst.toList[j]?) ∧
        (∀ j, j < i' → dst'.toList[off + j]? = src.toList[j]?) do
    dst[off + i] := src[i];
    i := i + 1

mp prove copySlice by
  mp_vcgen
  mp_case obligation.loop_step =>
    have := Range.split_usize hsplit
    have := Slice.bounded src
    have := Slice.bounded dst
    simp_all [copySlice.Pre, Slice.len, Range.toList, sizeMax_eq] <;> omega
  mp_case
    loop_step =>
    simp only [copySlice.Pre, Slice.len, Slice.toVector, Vector.toList_set, List.getElem?_set] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      try
        intro j hj
        try (by_cases hij : i' = j <;> simp_all)
        try (split <;> grind)
        try omega
    all_goals grind
  mp_case loop_exit => simp_all [Range.toList, copySlice.Post]
  all_goals try grind

/- Compact unread bytes of `buf` down to offset 0 and update `s`. -/
set_option mp.autoProve false in
public mp def RxState.compact (s : &mut RxState) (buf : &mut [UInt8]) requires
  RxState.Valid s buf.len ensures
  RxState.Compacted s s' buf.len ∧ RxState.unread s' buf'.toList = RxState.unread s buf.toList :
  Unit := do
  compactSlice (&mut buf) s.pos.toUsize s.len.toUsize;
  s.len := s.len - s.pos;
  s.pos := 0

mp prove RxState.compact by
  mp_vcgen
  mp_case pre.Millipede.Lib.BufIo.compactSlice =>
    have := Slice.bounded buf
    simp_all [RxState.compact.Pre, compactSlice.Pre, Slice.len, sizeMax_eq] <;> omega
  all_goals
    have := Slice.bounded buf
    try simp_all [RxState.compact.Pre, Slice.len, sizeMax_eq]
  all_goals try omega
  simp only [RxState.compact.Post, RxState.Compacted, RxState.SameStatus, compactSlice.Post,
    RxState.Valid, RxState.unread, Slice.len, UInt64.toNat_zero, List.drop_zero] at *
  have hlen : (s.len - s.pos).toNat = s.len.toNat - s.pos.toNat := by grind
  refine
    ⟨⟨by
        rw [hlen]
        omega, trivial, hlen, trivial, trivial⟩,
      ?_⟩
  rw [hlen]
  exact take_compact (by omega) (by grind) (by grind)

/- Advance `s.pos` past `n` unread bytes. -/
public mp def RxState.consume (s : &mut RxState) (n : usize) requires
  s.pos.toNat + n ≤ s.len.toNat ensures
  s'.pos.toNat = s.pos.toNat + n ∧ s'.len = s.len ∧ s'.eof = s.eof ∧ s'.err = s.err : Unit := do
  s.pos := s.pos + n.toUInt64

/- Return relative offset of first `b` in unread bytes of `buf`, or `s.len - s.pos` if absent. -/
set_option mp.autoProve false in
public mp def RxState.findByte (s : &RxState) (buf : &[UInt8]) (b : UInt8) requires
  RxState.Valid s buf.len ∧ s.len.toNat ≤ sizeMax ensures
  result ≤ s.len.toNat - s.pos.toNat ∧
    (result < s.len.toNat - s.pos.toNat →
      buf.toList[s.pos.toNat + result]?.map UInt8.toNat = some b) :
  usize := do
  let p := s.pos.toUsize;
  let avail := s.len.toUsize - p;
  let mut idx := avail
  for i in 0...<min avail sizeMax
      invariant _ _ => idx' ≤ avail ∧ (idx' < avail → buf.toList[p + idx']? = some b) do
    if idx == avail && buf[p + i] == b then
      idx := i
  return idx

mp prove RxState.findByte by
  mp_vcgen
  mp_case obligation.loop_step =>
    have := Range.split_usize hsplit;
    simp_all [RxState.findByte.Pre, Slice.len, Range.toList, sizeMax_eq] <;> omega
  mp_case loop_step =>
    have := Range.split_usize hsplit;
    simp_all [RxState.findByte.Pre, Slice.len, Slice.toVector] <;> grind
  all_goals simp_all [RxState.findByte.Pre, RxState.findByte.Post, Slice.len, sizeMax_eq] <;> grind

/- Append `src` to staged bytes in `buf` and advance `s.len`. -/
public mp def TxState.putSlice (s : &mut TxState) (buf : &mut [UInt8]) (src : &[UInt8]) requires
  s.len.toNat + src.len ≤ buf.len ensures
  TxState.Valid s' buf.len ∧ s'.len.toNat = s.len.toNat + src.len ∧ s'.err = s.err : Unit := do
  copySlice (&mut buf) s.len.toUsize src;
  s.len := s.len + src.len.toUInt64

/- Flush staged bytes at `buf[0..<s.len]` to `fd`. -/
public mp def TxState.flush (fd : UInt64) (s : &mut TxState) (buf : &[UInt8]) requires
  TxState.Valid s buf.len ensures
  TxState.Valid s' buf.len ∧
    (result = ok () → s'.len.toNat = 0) ∧ Trace.Always (Trace.Calls (.syscall 1)) events :
  Result Int64 Unit := do
  if s.err < 0 then
    return err s.err
  if s.len == 0 then
    return ok ()
  let n := s.len.toUsize;
  s.len := 0
  match tryWriteAll fd (&buf[0...<n]) with
  | ok _ =>
    return ok ()
  | err e =>
    s.err := e;
    return err e

/- Reset `r` for reading from `fd`. -/
public mp def BufReader.start (r : &mut BufReader) (fd : UInt64) ensures
  r'.fd.toNat = fd ∧ RxState.Empty r'.rx bufCap : Unit := do
  r.fd := fd;
  r.rx.pos := 0;
  r.rx.len := 0;
  r.rx.eof := false;
  r.rx.err := 0

/- Compact unread bytes in `r.buf` when `cond` holds. -/
set_option mp.autoProve false in
private mp def BufReader.compactIf (r : &mut BufReader) (cond : Bool) requires
  RxState.Valid r.rx bufCap ensures
  RxState.Valid r'.rx bufCap ∧ r'.fd = r.fd ∧ r'.rx.eof = r.rx.eof ∧ r'.rx.err = r.rx.err : Unit :=
  do
  if cond then
    compactSlice (&mut r.buf[0...<bufCap]) r.rx.pos.toUsize r.rx.len.toUsize
    r.rx.len := r.rx.len - r.rx.pos;
    r.rx.pos := 0

mp prove BufReader.compactIf by
  mp_vcgen
  mp_case
    pre.Millipede.Lib.BufIo.compactSlice =>
    simp_all [BufReader.compactIf.Pre, compactSlice.Pre, Slice.len, sizeMax_eq]
    omega
  all_goals
    simp_all [BufReader.compactIf.Pre, BufReader.compactIf.Post, compactSlice.Post, Slice.len,
        sizeMax_eq] <;>
      try
        (first
          | omega
          | grind)

/- Perform at most one `read` syscall into `r.buf`, compacting unread bytes first if full. -/
public mp def BufReader.fillOnce (r : &mut BufReader) requires RxState.Valid r.rx bufCap ensures
  RxState.Valid r'.rx bufCap ∧
    (∀ n, result = ok n → n ≤ bufCap) ∧
    (∀ e, result = err e → r'.rx.err = e) ∧ Trace.Always (Trace.Calls (.syscall 0)) events :
  Result Int64 usize := do
  if r.rx.err < 0 then
    return err r.rx.err
  if r.rx.eof then
    return ok 0
  if r.rx.len.toUsize ≥ bufCap && r.rx.pos == 0 then
    return ok 0
  BufReader.compactIf (&mut r) (r.rx.len.toUsize ≥ bufCap)
  let lo := r.rx.len.toUsize
  let raw := fdRead r.fd (&mut r.buf[lo...<bufCap])
  match readCount raw (bufCap - lo) with
  | ok n =>
    if n == 0 then
      r.rx.eof := true;
      return ok 0
    r.rx.len := r.rx.len + n.toUInt64;
    return ok n
  | err e =>
    r.rx.err := e;
    return err e

/- Refill `r` until at least `need` unread bytes are buffered, EOF occurs, or a read fails. -/
public mp def BufReader.fillUntil (r : &mut BufReader) (need : usize) requires
  RxState.Valid r.rx bufCap ∧ need ≤ bufCap ensures
  RxState.Valid r'.rx bufCap ∧
    (∀ avail,
      result = ok avail →
        avail = r'.rx.len.toNat - r'.rx.pos.toNat ∧ (avail < need → r'.rx.eof = true)) ∧
    Trace.Always (Trace.Calls (.syscall 0)) events :
  Result Int64 usize := do
  if r.rx.err < 0 then
    return err r.rx.err
  BufReader.compactIf (&mut r) (bufCap - r.rx.pos.toUsize < need)
  let mut errCode : Int64 := 0
  for _ in 0...<bufCap
      invariant _ _ =>
      RxState.Valid r'.rx bufCap ∧
        (errCode' < 0 → r'.rx.err = errCode') ∧ Trace.Always (Trace.Calls (.syscall 0)) events do
    if errCode == 0 && r.rx.len.toUsize - r.rx.pos.toUsize < need && !r.rx.eof then
      match BufReader.fillOnce (&mut r) with
      | ok _ =>
        errCode := 0
      | err e =>
        errCode := e
  if errCode < 0 then
    return err errCode
  if r.rx.len.toUsize - r.rx.pos.toUsize < need && !r.rx.eof then
    r.rx.err := errIo;
    return err errIo
  return ok (r.rx.len - r.rx.pos).toUsize

/- Read one byte from `r`, returning `err 0` on clean EOF or negated errno on error. -/
public mp def BufReader.readByte (r : &mut BufReader) requires RxState.Valid r.rx bufCap ensures
  RxState.Valid r'.rx bufCap ∧ Trace.Always (Trace.Calls (.syscall 0)) events :
  Result Int64 UInt8 := do
  let avail := try? BufReader.fillUntil (&mut r) 1
  if avail < 1 then
    return err 0
  let b := r.buf[r.rx.pos.toUsize];
  r.rx.pos := r.rx.pos + 1;
  return ok b

/- Reset `w` for writing to `fd`. -/
public mp def BufWriter.start (w : &mut BufWriter) (fd : UInt64) ensures
  w'.fd.toNat = fd ∧ TxState.Valid w'.tx bufCap ∧ w'.tx.len.toNat = 0 ∧ w'.tx.err = 0 : Unit := do
  w.fd := fd;
  w.tx.len := 0;
  w.tx.err := 0

/- Flush all staged bytes of `w` to `w.fd`. -/
public mp def BufWriter.flush (w : &mut BufWriter) requires TxState.Valid w.tx bufCap ensures
  TxState.Valid w'.tx bufCap ∧
    (result = ok () → w'.tx.len.toNat = 0) ∧ Trace.Always (Trace.Calls (.syscall 1)) events :
  Result Int64 Unit := do
  if w.tx.err < 0 then
    return err w.tx.err
  if w.tx.len == 0 then
    return ok ()
  let n := w.tx.len.toUsize;
  w.tx.len := 0
  match tryWriteAll w.fd (&w.buf[0...<n]) with
  | ok _ =>
    return ok ()
  | err e =>
    w.tx.err := e;
    return err e

/- Ensure at least `need` free bytes remain in `w.buf`, flushing first if needed. -/
public mp def BufWriter.ensureRoom (w : &mut BufWriter) (need : usize) requires
  TxState.Valid w.tx bufCap ∧ need ≤ bufCap ensures
  TxState.Valid w'.tx bufCap ∧
    (result = ok () → w'.tx.len.toNat + need ≤ bufCap) ∧
    Trace.Always (Trace.Calls (.syscall 1)) events :
  Result Int64 Unit := do
  if bufCap - w.tx.len.toUsize ≥ need then
    if w.tx.err < 0 then
      return err w.tx.err
    return ok ()
  return BufWriter.flush (&mut w)

/- Buffer a single byte `b` in `w`, flushing first if `w.buf` is full. -/
public mp def BufWriter.writeByte (w : &mut BufWriter) (b : UInt8) requires
  TxState.Valid w.tx bufCap ensures
  TxState.Valid w'.tx bufCap ∧ Trace.Always (Trace.Calls (.syscall 1)) events : Result Int64 Unit :=
  do
  try? BufWriter.ensureRoom (&mut w) 1
  w.buf[w.tx.len.toUsize] := b;
  w.tx.len := w.tx.len + 1;
  return ok ()

/- Write every byte of `src` through `w`, bypassing `w.buf` for large slices after flushing. -/
public mp def BufWriter.writeSlice (w : &mut BufWriter) (src : &[UInt8]) requires
  TxState.Valid w.tx bufCap ensures
  TxState.Valid w'.tx bufCap ∧ Trace.Always (Trace.Calls (.syscall 1)) events : Result Int64 Unit :=
  do
  if w.tx.err < 0 then
    return err w.tx.err
  if src.len ≤ bufCap - w.tx.len.toUsize then
    copySlice (&mut w.buf[0...<bufCap]) w.tx.len.toUsize src;
    w.tx.len := w.tx.len + src.len.toUInt64;
    return ok ()
  try? BufWriter.flush (&mut w)
  if src.len ≤ bufCap then
    copySlice (&mut w.buf[0...<bufCap]) w.tx.len.toUsize src;
    w.tx.len := w.tx.len + src.len.toUInt64;
    return ok ()
  match tryWriteAll w.fd src with
  | ok _ =>
    return ok ()
  | err e =>
    w.tx.err := e;
    return err e

end Millipede.Lib.BufIo

mp unit
