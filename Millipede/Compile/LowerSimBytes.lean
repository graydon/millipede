module

public import Millipede.Compile.LowerSimHoare

/-!
# Straight-line and looped code over bytes

This module proves simulation for the byte-level lowering helpers `bytesToWord`, `copyBytes`, and
`zeroBytes`, together with the shared byte-list, byte-overlay, memory-span separation, and value
encoding lemmas. All tiled byte transfers rest on `FlatSpec.pieces`, `FlatSpec.loopCount`,
`FlatSpec.advance`, and `tiledWrite_unrolled`.

`bytesToWord_reaches` folds a run of bytes into a little-endian word in a register.
`copyBytes_reaches` and `zeroBytes_reaches` copy or zero a byte span piece by piece or with a
`wordLoop` over full words followed by a tiled tail, charging one unit of cost per loop iteration.
`Bytes.overlay` and `Memory.WritesOnly` provide disjoint-span framing for callers across lowering
and linking.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
-- Shared word width, Flat context, and starting state across byte-transfer theorems.
variable {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w}

/-! ## Bytes, memory ranges, and little-endian numbers -/

/-- Reading `count` bytes yields a list of length `count`, from `List.length_map` and
`List.length_range`. -/
public theorem readBytes_length (mem : Memory) (addr count : Nat) :
    (mem.readBytes addr count).length = count := by
  simp only [Memory.readBytes, List.length_map, List.length_range]

/-- Reading `m + n` bytes splits into the first `m` bytes followed by `n` bytes at `addr + m`,
by `List.range_add`. -/
public theorem readBytes_add (mem : Memory) (addr m n : Nat) :
    mem.readBytes addr (m + n) = mem.readBytes addr m ++ mem.readBytes (addr + m) n := by
  simp only [Memory.readBytes, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

/-- Taking the first `k` bytes of `readBytes addr n` when `k ≤ n` yields `readBytes addr k`. -/
private theorem readBytes_take {mem : Memory} {addr n k : Nat} (h : k ≤ n) :
    (mem.readBytes addr n).take k = mem.readBytes addr k := by
  have hSplit : n = k + (n - k) := by omega
  have hLen := readBytes_length mem addr k
  rw [hSplit, readBytes_add, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

/-- Slicing `len` bytes at offset `k` out of `readBytes addr n` yields `readBytes (addr + k)
len`. -/
private theorem readBytes_drop_take {mem : Memory} {addr n k len : Nat} (h : k + len ≤ n) :
    ((mem.readBytes addr n).drop k).take len = mem.readBytes (addr + k) len := by
  have hSplit : n = k + (len + (n - k - len)) := by omega
  have hK := readBytes_length mem addr k
  have hL := readBytes_length mem (addr + k) len
  rw [hSplit, readBytes_add, readBytes_add, List.drop_append_of_le_length (by omega),
    List.drop_of_length_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

/-- Little-endian decoding of appended byte lists shifts the second list by `256 ^ xs.length`. -/
private theorem bytesToNat_append (xs ys : List UInt8) :
    Layout.bytesToNat (xs ++ ys) =
      Layout.bytesToNat xs + 256 ^ xs.length * Layout.bytesToNat ys := by
  induction xs with
  | nil => simp [Layout.bytesToNat]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, Layout.bytesToNat, ih, Nat.pow_succ, Nat.mul_add,
      Nat.mul_left_comm 256, Nat.mul_assoc, Nat.add_assoc]

/-- Little-endian decoding of `xs` is strictly below `256 ^ xs.length`, by induction on `xs`. -/
public theorem bytesToNat_lt (xs : List UInt8) : Layout.bytesToNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b _ ih =>
    have : b.toNat < 256 := b.toNat_lt_size
    simp only [List.length_cons, Layout.bytesToNat, Nat.pow_succ]
    omega

/-- Or-ing a number shifted above another below `2 ^ shift` adds them. -/
private theorem ofNat_or_shiftLeft {w low high shift : Nat} (lowLt : low < 2 ^ shift)
    (fits : low + high * 2 ^ shift < 2 ^ w) :
    BitVec.ofNat w low ||| BitVec.ofNat w high <<< shift =
      BitVec.ofNat w (low + high * 2 ^ shift) := by
  apply BitVec.eq_of_toNat_eq
  have : high < 2 ^ w :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right high (Nat.two_pow_pos shift)) (by omega)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show low < 2 ^ w by omega), Nat.mod_eq_of_lt fits,
    Nat.mod_eq_of_lt (show high * 2 ^ shift < 2 ^ w by omega)]
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lowLt, Nat.shiftLeft_eq]
  omega

/-- Every Flat memory access width covers at least one byte, by cases on `width`. -/
public theorem Width.bytes_pos (width : Flat.Width) : 0 < width.bytes := by cases width <;> decide

/-- Any sub-range inside a readable memory range is also readable, by shifting indices in
`Memory.readable`. -/
public theorem readable_within {mem : Memory} {addr count : Nat}
    (h : mem.readable addr count = true) {start len : Nat} (inside : start + len ≤ count) :
    mem.readable (addr + start) len = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

/-- Any sub-range inside a writable memory range is also writable, by shifting indices in
`Memory.writable`. -/
public theorem writable_within {mem : Memory} {addr count : Nat}
    (h : mem.writable addr count = true) {start len : Nat} (inside : start + len ≤ count) :
    mem.writable (addr + start) len = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

/-- The address `offset` bytes past a word that holds `base` is `base + offset` when that does
not wrap, by `BitVec.toNat_add` and `Nat.mod_eq_of_lt`. -/
public theorem effectiveAddr_ofNat {w base offset : Nat} (fits : base + offset < 2 ^ w)
    {word : Word w} (h : word.toNat = base) : effectiveAddr word offset = base + offset := by
  simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt fits]

/-! ## Reading a word from bytes -/

/-- What `bytesToWord` needs of the state it runs from. This is proof-only evidence. -/
public structure WordReadOk {w : Nat} (alloc : Alloc) (st : Flat.State w)
    (size src offset dst : Nat) : Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the address slot was allocated before -/
  srcBelow : src < alloc.nextSlot
  /-- the target slot was allocated before -/
  dstBelow : dst < alloc.nextSlot
  /-- they differ -/
  apart : dst ≠ src
  /-- at most a word is read -/
  small : size ≤ w / 8
  /-- the run ends at most at `2 ^ w` -/
  fits : (st.frame.slots src).toNat + offset + size ≤ 2 ^ w
  /-- the run is readable -/
  readable : st.mem.readable ((st.frame.slots src).toNat + offset) size = true

/-- Or-ing the number of the next bytes of a run, shifted above the number of the first `o`
bytes, gives the number of both, when they fit in a word. -/
private theorem orPiece {w : Nat} (hw : w = 32 ∨ w = 64) (mem : Memory) (base o count : Nat)
    (fits : o + count ≤ w / 8) :
    BitVec.ofNat w (Layout.bytesToNat (mem.readBytes base o)) |||
        BitVec.ofNat w (Layout.bytesToNat (mem.readBytes (base + o) count)) <<< (8 * o) =
      BitVec.ofNat w (Layout.bytesToNat (mem.readBytes base (o + count))) := by
  have pow : ∀ n, (256 : Nat) ^ n = 2 ^ (8 * n) := fun n => by rw [Nat.pow_mul]
  have lowLt := bytesToNat_lt (mem.readBytes base o)
  have allLt := bytesToNat_lt (mem.readBytes base (o + count))
  have : 2 ^ (8 * (o + count)) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (by rcases hw with rfl | rfl <;> omega)
  simp only [readBytes_length, pow] at lowLt allLt
  have sum :
    Layout.bytesToNat (mem.readBytes base o) +
        Layout.bytesToNat (mem.readBytes (base + o) count) * 2 ^ (8 * o) =
      Layout.bytesToNat (mem.readBytes base (o + count)) := by
    rw [readBytes_add, bytesToNat_append, readBytes_length, pow, Nat.mul_comm]
  rw [ofNat_or_shiftLeft lowLt (by omega), sum]

/-- Single piece Hoare step for `bytesToWord`, loading `width` bytes, shifting by `8 * o`, and
or-ing into `dst`. -/
private theorem bytesToWord_piece {alloc : Alloc} {size src offset dst o : Nat} {width : Flat.Width}
    (ok : WordReadOk alloc st size src offset dst) (inside : o + width.bytes ≤ size) :
    FlatSpec ctx (Footprint.slot alloc.nextSlot dst) 0
      (fun cur =>
        cur.mem = st.mem ∧
          cur.frame.slots src = st.frame.slots src ∧
          cur.frame.slots dst =
            BitVec.ofNat w
              (Layout.bytesToNat (st.mem.readBytes ((st.frame.slots src).toNat + offset) o)))
      (seqs
        [.load alloc.nextSlot width (.slot src) (offset + o),
          .bin alloc.nextSlot .shl (.slot alloc.nextSlot) (.imm (8 * o)),
          .bin dst .bor (.slot dst) (.slot alloc.nextSlot)])
      (fun cur =>
        cur.mem = st.mem ∧
          cur.frame.slots src = st.frame.slots src ∧
          cur.frame.slots dst =
            BitVec.ofNat w
              (Layout.bytesToNat
                (st.mem.readBytes ((st.frame.slots src).toNat + offset) (o + width.bytes)))) := by
  intro cur h
  have hBits := ok.bits
  have hSmall := ok.small
  have hFits := ok.fits
  have hPos := Width.bytes_pos width
  have hDstNeT : dst ≠ alloc.nextSlot := Nat.ne_of_lt ok.dstBelow
  have hSrcNeT : src ≠ alloc.nextSlot := Nat.ne_of_lt ok.srcBelow
  let base := (st.frame.slots src).toNat + offset
  have hLoad :=
    Reaches.load (ctx := ctx) (st := cur) (dst := alloc.nextSlot) (width := width) (base :=
      .slot src) (offset := offset + o) (addr := base + o)
      (by
        rw [Nat.add_assoc, Flat.Operand.eval, h.2.1]
        exact effectiveAddr_ofNat (by omega) rfl)
      (by
        rw [h.1]
        exact readable_within ok.readable (by omega))
  let tail :=
    seqs
      [.bin alloc.nextSlot .shl (.slot alloc.nextSlot) (.imm (8 * o)),
        .bin dst .bor (.slot dst) (.slot alloc.nextSlot)]
  have hSh : 8 * o % 2 ^ w % w = 8 * o := by rcases hBits with rfl | rfl <;> omega
  refine
    ⟨_, Reaches.seqs_cons hLoad (Reaches.of_isPure (code := tail) rfl),
      ⟨fun k hk => by
        simp only [Footprint.slot, not_or, Nat.not_le] at hk
        simp [tail, seqs, runPure, Frame.set_slots, hk.1, Nat.ne_of_lt hk.2], rfl, fun _ => rfl,
        rfl, rfl⟩,
      h.1, by simp [tail, seqs, runPure, Frame.set_slots, hSrcNeT, ok.apart.symm, h.2.1], ?_⟩
  simpa only [base, tail, seqs, runPure, Flat.Operand.eval, Flat.BinOp.eval, Frame.set_slots,
    hDstNeT, ↓reduceIte, h.2.2, h.1, readNat_eq_bytesToNat, BitVec.toNat_ofNat, hSh] using
    orPiece hBits st.mem base o width.bytes (by omega)

/-- `bytesToWord` leaves the little-endian number of the bytes it reads in its target slot and
changes no other slot allocated before it, by running `FlatSpec.pieces` over `bytesToWord_piece`. -/
public theorem bytesToWord_reaches {alloc after : Alloc} {size src offset dst : Nat}
    {code : Flat.Stmt} (lowered : bytesToWord (w / 8) size src offset dst alloc = .ok (code, after))
    {st : Flat.State w} (ok : WordReadOk alloc st size src offset dst) :
    ∃ st',
      Reaches ctx code st st' ∧
        OnlyFresh alloc
          { st with
            frame :=
              st.frame.set dst
                (BitVec.ofNat w
                  (Layout.bytesToNat
                    (st.mem.readBytes ((st.frame.slots src).toNat + offset) size))) }
          st' := by
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases ok.bits with rfl | rfl <;> simp
  simp only [bytesToWord] at lowered
  have hF := freshSlot_bind_ok lowered
  obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF
  let base := (st.frame.slots src).toNat + offset
  let spec : TiledSpec w :=
    { ctx := ctx, fp := Footprint.slot alloc.nextSlot dst, wordBytes := w / 8
      body := fun (o, width) =>
        [.load alloc.nextSlot width (.slot src) (offset + o),
          .bin alloc.nextSlot .shl (.slot alloc.nextSlot) (.imm (8 * o)),
          .bin dst .bor (.slot dst) (.slot alloc.nextSlot)]
      inv := fun c cur =>
        cur.mem = st.mem ∧
          cur.frame.slots src = st.frame.slots src ∧
          cur.frame.slots dst = BitVec.ofNat w (Layout.bytesToNat (st.mem.readBytes base c)) }
  have hInit :=
    FlatSpec.conseq
      (FlatSpec.mov (ctx := ctx) (fp := Footprint.slot alloc.nextSlot dst) (dst := dst) (src :=
        .imm 0) (Q := spec.inv 0) (Or.inl rfl))
      (fun cur (hEq : cur = st) => by
        subst hEq
        simp [spec, Frame.set_slots, ok.apart.symm, Flat.Operand.eval, Memory.readBytes,
          Layout.bytesToNat])
      fun _ h => h
  have hPieces :=
    FlatSpec.pieces spec (size := size) wb fun o width _ inside => bytesToWord_piece ok inside
  obtain ⟨st', r⟩ := FlatSpec.seqs_cons hInit hPieces st rfl
  refine
    ⟨st', r.reach, fun k hk => ?_, r.frame.dataAddr, r.frame.mem rfl, r.frame.world, by
      simpa using r.frame.cost⟩
  by_cases hEq : k = dst
  · subst hEq
    simpa [Frame.set_slots, base] using r.post.2.2
  · simp only [Frame.set_slots, hEq, ↓reduceIte]
    exact
      r.frame.slots k
        (by
          simp only [Footprint.slot]
          omega)

/-! ## Values in memory -/

/-- Chunks that each take `size` bytes, made by a step that may fail, take `size` bytes per
element together. -/
public theorem mapM_flatten_length {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List α) (chunks : List (List UInt8)),
      xs.mapM f = some chunks → chunks.flatten.length = xs.length * size
  | [], chunks, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, chunks, h => by
    rw [List.mapM_cons] at h
    obtain ⟨chunk, hx, hMapTail⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, hrest, hEq⟩ := Option.bind_eq_some_iff.1 hMapTail
    cases hEq
    simp [each x chunk hx, mapM_flatten_length each xs rest hrest, Nat.add_mul, Nat.add_comm]

mutual
/-- A value's bytes with its references as addresses take its type's size. -/
public theorem Ty.encodeIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (ty : Ty) → ∀ v bytes, Ty.encodeIn width homeOf ty v = some bytes → bytes.length = ty.size width
  | .unit, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq, Option.some.injEq] at h
    subst h
    rfl
  | .scalar s, v, bytes, h => (Layout.roundTrip width (.scalar s) v bytes h).1
  | .arr elem len, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    next same =>
      obtain ⟨chunks, hchunks, rfl⟩ := h
      rw [mapM_flatten_length (Ty.encodeIn_length width homeOf elem) _ chunks hchunks, same]
      rfl
  | .struct fields _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := TyList.encodeFieldsIn_length width homeOf fields _ 0 inner hinner
    have :=
      Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
        (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [Ty.size, Ty.shape, Layout.structShape, List.length_append, Layout.zeros_length] at *
    omega
  | .enum payloads _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨payload, hpayload, rfl⟩ := h
    exact
      (Layout.enumBytes_spec width _ ‹_›
          (TyList.encodeAtIn_length width homeOf payloads _ _ payload hpayload)).size
  | .ref _ _, v, bytes, h => by
    cases v <;> simp [Ty.encodeIn] at h
    obtain ⟨_, _, rfl⟩ := h
    simp only [Ty.size, Ty.shape, Memory.natBytes_length]
  | .slice _ _, _, _, h => by simp only [Ty.encodeIn, reduceCtorEq] at h
  | .slots elem len, v, bytes, h => (Layout.roundTrip width (.slots elem len) v bytes h).1
/-- A structure's fields from `offset`, with references as addresses, end where the last field
ends. -/
public theorem TyList.encodeFieldsIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (fields : TyList) →
      ∀ vs offset bytes,
        TyList.encodeFieldsIn width homeOf fields vs offset = some bytes →
          offset + bytes.length = Layout.fieldsEnd (fields.shapes width) offset
  | .nil, vs, offset, bytes, h => by
    cases vs <;> simp only [TyList.encodeFieldsIn, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact Nat.add_zero _
  | .cons t ts, [], _, _, h => by simp only [TyList.encodeFieldsIn, reduceCtorEq] at h
  | .cons t ts, v :: rest, offset, bytes, h => by
    simp only [TyList.encodeFieldsIn] at h
    split at h <;> cases h
    have := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
    have := Ty.encodeIn_length width homeOf t v _ ‹_›
    have := TyList.encodeFieldsIn_length width homeOf ts rest _ _ ‹_›
    simp only [Ty.size, Ty.align, TyList.shapes, Layout.fieldsEnd, List.length_append,
      Layout.zeros_length] at *
    omega
/-- The payload of constructor `tag`, with references as addresses, fits in the largest
payload. -/
private theorem TyList.encodeAtIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (payloads : TyList) →
      ∀ tag v bytes,
        TyList.encodeAtIn width homeOf payloads tag v = some bytes →
          bytes.length ≤ Layout.maxSize (payloads.shapes width)
  | .nil, _, _, _, h => by simp only [TyList.encodeAtIn, reduceCtorEq] at h
  | .cons t ts, 0, v, bytes, h => by
    rw [Ty.encodeIn_length width homeOf t v bytes h]
    exact Nat.le_max_left _ _
  | .cons t ts, k + 1, v, bytes, h => by
    have := TyList.encodeAtIn_length width homeOf ts k v bytes h
    simp only [TyList.shapes, Layout.maxSize]
    omega
end

mutual
/-- A value of a type that holds no reference has the same bytes in memory as its encoding. -/
public theorem Ty.encodeIn_eq (width : Width) (homeOf : Path → Option PathHome) :
    (ty : Ty) → Ty.holdsRef ty = false → ∀ v, Ty.encodeIn width homeOf ty v = ty.encode width v
  | .unit, _, v => by cases v <;> rfl
  | .scalar _, _, _ => rfl
  | .arr elem len, h, v => by
    have same := funext (Ty.encodeIn_eq width homeOf elem (by simpa [Ty.holdsRef] using h))
    cases v <;> simp [Ty.encodeIn, Ty.encode, same]
  | .struct fields _, h, v => by
    have same := TyList.encodeFieldsIn_eq width homeOf fields (by simpa [Ty.holdsRef] using h)
    cases v <;> simp [Ty.encodeIn, Ty.encode, same]
  | .enum payloads _, h, v => by
    have same := TyList.encodeAtIn_eq width homeOf payloads (by simpa [Ty.holdsRef] using h)
    cases v <;> simp [Ty.encodeIn, Ty.encode, same]
  | .ref _ _, h, _ => by simp [Ty.holdsRef] at h
  | .slice _ _, h, _ => by simp [Ty.holdsRef] at h
  | .slots _ _, _, _ => rfl
/-- A structure's fields hold no reference, so their bytes in memory are their encoding. -/
private theorem TyList.encodeFieldsIn_eq (width : Width) (homeOf : Path → Option PathHome) :
    (fields : TyList) →
      Ty.holdsRef.TyList.holdsRef fields = false →
        ∀ vs offset,
          TyList.encodeFieldsIn width homeOf fields vs offset = fields.encodeFields width vs offset
  | .nil, _, vs, _ => by cases vs <;> rfl
  | .cons _ _, _, [], _ => rfl
  | .cons t ts, h, v :: rest, offset => by
    have := Bool.or_eq_false_iff.1 h
    simp only [TyList.encodeFieldsIn, TyList.encodeFields, Ty.encodeIn_eq width homeOf t this.1,
      TyList.encodeFieldsIn_eq width homeOf ts this.2]
    cases Ty.encode width t v <;> cases TyList.encodeFields width ts rest _ <;> rfl
/-- An enum's payloads hold no reference, so their bytes in memory are their encoding. -/
public theorem TyList.encodeAtIn_eq (width : Width) (homeOf : Path → Option PathHome) :
    (payloads : TyList) →
      Ty.holdsRef.TyList.holdsRef payloads = false →
        ∀ tag v, TyList.encodeAtIn width homeOf payloads tag v = payloads.encodeAt width tag v
  | .nil, _, _, _ => rfl
  | .cons t _, h, 0, v => Ty.encodeIn_eq width homeOf t (Bool.or_eq_false_iff.1 h).1 v
  | .cons _ ts, h, k + 1, v => TyList.encodeAtIn_eq width homeOf ts (Bool.or_eq_false_iff.1 h).2 k v
end

/-- How a `loop` ends when its body ends with `out`, which is not `br 0`. -/
@[expose]
public def loopExit : Flat.Outcome w → Flat.Outcome w
  | .branch (d + 1) st => .branch d st
  | out => out

/-- When a loop body exits without `br 0`, the loop ends with `loopExit out`. -/
private theorem loopExit_step {body : Flat.Stmt} {ctx : Flat.Ctx w} {st : Flat.State w}
    {out : Flat.Outcome w} (h : Ends ctx body st out) (ne : ∀ st', out ≠ .branch 0 st') :
    Ends ctx (.loop body) st (loopExit out) := by
  obtain ⟨fueled, fuel, e⟩ := h
  cases out with
  | branch d _ =>
    cases d with
    | zero => exact absurd rfl (ne _)
    | succ d =>
      exact
        ⟨by simp only [loopExit, ne_eq, reduceCtorEq, not_false_eq_true], fuel + 1, by
          simp only [loopExit, Flat.exec, e]⟩
  | outOfFuel => exact absurd rfl fueled
  | _ =>
    exact
      ⟨by simp only [loopExit, ne_eq, reduceCtorEq, not_false_eq_true], fuel + 1, by
        simp only [loopExit, Flat.exec, e]⟩

/-- Bounded-iteration induction helper proving `Ends.loop`. -/
private theorem Ends.loop_aux {body : Flat.Stmt} (inv : Nat → Flat.State w → Prop)
    (done : Flat.Outcome w → Prop) (count : Nat)
    (step :
      ∀ i st,
        i ≤ count →
          inv i st →
          (i < count ∧ ∃ st', Ends ctx body st (.branch 0 st') ∧ inv (i + 1) st') ∨
            ∃ out, Ends ctx body st out ∧ (∀ st', out ≠ .branch 0 st') ∧ done out) :
    ∀ k i st,
      count - i = k →
        i ≤ count → inv i st → ∃ out, Ends ctx (.loop body) st (loopExit out) ∧ done out
  | 0, i, st, h, le, holds => by
    rcases step i st le holds with hCont | ⟨out, hExit⟩
    · have := hCont.1
      omega
    exact ⟨out, loopExit_step hExit.1 hExit.2.1, hExit.2.2⟩
  | k + 1, i, st, h, le, holds => by
    rcases step i st le holds with hCont | ⟨out, hExit⟩
    · obtain ⟨st', hBodyEnds, next⟩ := hCont.2
      obtain ⟨_, fuel, e⟩ := hBodyEnds
      obtain ⟨out, hEnds, ok⟩ :=
        Ends.loop_aux inv done count step k (i + 1) st' (by omega) (by omega) next
      obtain ⟨fueled, fuel', e'⟩ := hEnds
      have hBody := exec_more (input := ⟨ctx, body, st⟩) e (by simp) (Nat.le_max_left fuel fuel')
      have hLoop :=
        exec_more (input := ⟨ctx, .loop body, st'⟩) e' fueled (Nat.le_max_right fuel fuel')
      exact
        ⟨out,
          ⟨fueled, max fuel fuel' + 1, by
            simp only [Flat.exec, hBody]
            exact hLoop⟩,
          ok⟩
    · exact ⟨out, loopExit_step hExit.1 hExit.2.1, hExit.2.2⟩

/-- A `loop` whose body either runs an iteration by `br 0` from `inv i` to `inv (i + 1)` while
`i < count`, or ends some other way that `done` accepts, ends that way. -/
public theorem Ends.loop {body : Flat.Stmt} (inv : Nat → Flat.State w → Prop)
    (done : Flat.Outcome w → Prop) (count : Nat)
    (step :
      ∀ i st,
        i ≤ count →
          inv i st →
          (i < count ∧ ∃ st', Ends ctx body st (.branch 0 st') ∧ inv (i + 1) st') ∨
            ∃ out, Ends ctx body st out ∧ (∀ st', out ≠ .branch 0 st') ∧ done out) :
    ∀ i st, i ≤ count → inv i st → ∃ out, Ends ctx (.loop body) st (loopExit out) ∧ done out :=
  fun i st le holds => Ends.loop_aux inv done count step (count - i) i st rfl le holds

/-! ## Copying bytes -/

/-- Writing an empty byte list leaves memory unchanged, by function extensionality on bytes. -/
public theorem writeBytes_nil (mem : Memory) (addr : Nat) : mem.writeBytes addr [] = mem := by
  cases mem
  simp only [Memory.writeBytes, List.length_nil]
  congr
  funext a
  simp
  omega

/-- Writing `xs` at `addr` followed by `ys` at `addr + xs.length` writes `xs ++ ys` at `addr`,
by case analysis on each byte address. -/
public theorem writeBytes_append (mem : Memory) (addr : Nat) (xs ys : List UInt8) :
    (mem.writeBytes addr xs).writeBytes (addr + xs.length) ys = mem.writeBytes addr (xs ++ ys) := by
  cases mem
  simp only [Memory.writeBytes, List.length_append, Memory.mk.injEq, and_true]
  funext a
  by_cases hys : addr + xs.length ≤ a ∧ a < addr + xs.length + ys.length
  · simp [hys, show addr ≤ a ∧ a < addr + (xs.length + ys.length) by omega,
      List.getElem?_append_right (by omega : xs.length ≤ a - addr),
      show a - addr - xs.length = a - (addr + xs.length) by omega]
  · by_cases hxs : addr ≤ a ∧ a < addr + xs.length
    · simp [hys, hxs, show a < addr + (xs.length + ys.length) by omega,
        List.getElem?_append_left (by omega : a - addr < xs.length)]
    · simp [hys, hxs, show ¬(addr ≤ a ∧ a < addr + (xs.length + ys.length)) by omega]

/-- Reading a range disjoint from a byte write returns the original bytes, by `List.map_congr_left`
on the read indices. -/
public theorem readBytes_writeBytes_apart (mem : Memory) {addr count at_ : Nat} (data : List UInt8)
    (apart : addr + count ≤ at_ ∨ at_ + data.length ≤ addr) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, Memory.writeBytes]
  exact
    List.map_congr_left fun i mem => by
      simp at mem
      simp only [show ¬(at_ ≤ addr + i ∧ addr + i < at_ + data.length) from by omega, ↓reduceIte]

/-- Writing bytes preserves memory readability, because regions do not change. -/
@[simp]
public theorem readable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).readable addr count = mem.readable addr count :=
  rfl

/-- Writing bytes preserves memory writability, because regions do not change. -/
@[simp]
public theorem writable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).writable addr count = mem.writable addr count :=
  rfl

/-- Encoding the little-endian integer decoded from `bytes` recovers `bytes`, by induction on
`bytes`. -/
public theorem natBytes_bytesToNat :
    ∀ bytes : List UInt8, Memory.natBytes (Layout.bytesToNat bytes) bytes.length = bytes
  | [] => rfl
  | b :: bs => by
    have : b.toNat < 256 := b.toNat_lt_size
    simp [Memory.natBytes_succ, Layout.bytesToNat, natBytes_bytesToNat bs,
      show (b.toNat + 256 * Layout.bytesToNat bs) / 256 = Layout.bytesToNat bs by omega]

/-- Advancing a prefix byte write `bytes.take k` by `writeNat` at `dstAddr + k` yields
`bytes.take (k + len)` whenever `natBytes val len` matches the next `len` bytes, by
`writeBytes_append` and `List.take_add`. -/
public theorem writeNat_take_step {mem : Memory} {dstAddr k len val : Nat} {bytes : List UInt8}
    (hFits : k + len ≤ bytes.length) (hSlice : Memory.natBytes val len = (bytes.drop k).take len) :
    (mem.writeBytes dstAddr (bytes.take k)).writeNat (dstAddr + k) len val =
      mem.writeBytes dstAddr (bytes.take (k + len)) := by
  have hLen : (bytes.take k).length = k := by
    simp only [List.length_take]
    omega
  rw [Memory.writeNat, hSlice, show dstAddr + k = dstAddr + (bytes.take k).length by rw [hLen],
    writeBytes_append, ← List.take_add]

/-! ## Byte overlays and memory-span separation -/

/-- Bytes `L` with `b` written over them starting at byte offset `off`. -/
@[expose]
public def Bytes.overlay (L : List UInt8) (off : Nat) (b : List UInt8) : List UInt8 :=
  L.take off ++ b ++ L.drop (off + b.length)

/-- Overlaying `b` inside `L` preserves the total byte length, by length arithmetic on `take` and
`drop`. -/
public theorem Bytes.overlay_length {L b : List UInt8} {off : Nat}
    (fits : off + b.length ≤ L.length) : (Bytes.overlay L off b).length = L.length := by
  simp only [Bytes.overlay, List.length_append, List.length_take, List.length_drop]
  omega

/-- Overlaying an empty byte list leaves `L` unchanged, by `List.take_append_drop`. -/
@[simp]
public theorem Bytes.overlay_nil (L : List UInt8) (off : Nat) : Bytes.overlay L off [] = L := by
  simp [Bytes.overlay]

/-- Bytes zero over `[lo, hi)` stay zero there when bytes are overlaid before `lo`, by splitting
indices across `take`, `b`, and `drop`. -/
public theorem Bytes.overlay_zero {L b : List UInt8} {off lo hi : Nat}
    (zero : ∀ i (h : i < L.length), lo ≤ i → i < hi → L[i] = 0) (before : off + b.length ≤ lo) :
    ∀ i (h : i < (Bytes.overlay L off b).length),
      lo ≤ i → i < hi → (Bytes.overlay L off b)[i] = 0 := by
  intro i h lo' hi'
  simp only [Bytes.overlay, List.getElem_append, List.getElem_take, List.getElem_drop,
    List.length_append, List.length_take, List.length_drop] at h ⊢
  split
  · split
    · exact zero i (by omega) lo' hi'
    · omega
  · exact zero _ (by omega) (by omega) (by omega)

/-- A slice of bytes that are all zero over `[a, a + k)` equals `Layout.zeros k`. -/
private theorem take_drop_zeros {L : List UInt8} {a k : Nat} (fit : a + k ≤ L.length)
    (zero : ∀ i (h : i < L.length), a ≤ i → i < a + k → L[i] = 0) :
    (L.drop a).take k = Layout.zeros k :=
  List.ext_getElem
    (by
      simp [Layout.zeros]
      omega)
    fun i _ h₂ => by
    have hK : i < k := by
      simp [Layout.zeros] at h₂
      omega
    simp only [List.getElem_take, List.getElem_drop, Layout.zeros, List.getElem_replicate]
    exact zero (a + i) (by omega) (by omega) (by omega)

/-- Two runs of bytes overlaid over zero bytes, the second after the first, leave them with the
zeros between, by rewriting `take` and `drop` via `take_drop_zeros`. -/
public theorem Bytes.overlay_overlay {L b c : List UInt8} {off gap gap' : Nat}
    (fits : off + gap + b.length + gap' + c.length ≤ L.length)
    (zero :
      ∀ i (h : i < L.length), off ≤ i → i < off + gap + b.length + gap' + c.length → L[i] = 0) :
    Bytes.overlay (Bytes.overlay L (off + gap) b) (off + gap + b.length + gap') c =
      Bytes.overlay L off (Layout.zeros gap ++ b ++ Layout.zeros gap' ++ c) := by
  have ht1 : (L.take (off + gap) ++ b).length = off + gap + b.length := by
    simp
    omega
  have h1 :=
    take_drop_zeros (a := off) (k := gap) (by omega) fun i h lo hi => zero i h lo (by omega)
  have h2 :
    (Bytes.overlay L (off + gap) b).take (off + gap + b.length + gap') =
      L.take off ++ Layout.zeros gap ++ b ++ Layout.zeros gap' := by
    have hLe : (L.take (off + gap) ++ b).length ≤ off + gap + b.length + gap' := by
      rw [ht1]
      omega
    rw [Bytes.overlay, List.take_append, List.take_of_length_le hLe, ht1, Nat.add_sub_cancel_left,
      List.take_add, h1, take_drop_zeros (by omega) fun i h lo hi => zero i h (by omega) (by omega)]
  have h3 :
    (Bytes.overlay L (off + gap) b).drop (off + gap + b.length + gap' + c.length) =
      L.drop (off + gap + b.length + gap' + c.length) := by
    have hLe : (L.take (off + gap) ++ b).length ≤ off + gap + b.length + gap' + c.length := by
      rw [ht1]
      omega
    rw [Bytes.overlay, List.drop_append, List.drop_eq_nil_of_le hLe, List.nil_append, ht1,
      List.drop_drop]
    congr 1
    omega
  have h4 :
    off + (Layout.zeros gap ++ b ++ Layout.zeros gap' ++ c).length =
      off + gap + b.length + gap' + c.length := by
    simp [Layout.zeros]
    omega
  rw [Bytes.overlay, h2, h3, Bytes.overlay, h4]
  simp [List.append_assoc]

/-- Writing `inner` at `addr + off` after writing `outer` at `addr` equals writing
`Bytes.overlay outer off inner` at `addr`, by extensionality on each byte address. -/
public theorem Bytes.writeBytes_overlay (mem : Memory) (addr off : Nat) (outer inner : List UInt8)
    (inside : off + inner.length ≤ outer.length) :
    (mem.writeBytes addr outer).writeBytes (addr + off) inner =
      mem.writeBytes addr (Bytes.overlay outer off inner) := by
  simp only [Memory.writeBytes, Memory.mk.injEq, and_true]
  funext a
  have hl : (outer.take off).length = off := by
    simp only [List.length_take]
    omega
  rw [Bytes.overlay_length inside]
  by_cases hi : addr + off ≤ a ∧ a < addr + off + inner.length
  · simp only [hi, show addr ≤ a ∧ a < addr + outer.length by omega, and_self, ↓reduceIte,
      Bytes.overlay, List.getD_eq_getElem?_getD]
    have hLeft : a - addr < (outer.take off ++ inner).length := by
      simp [hl]
      omega
    rw [List.getElem?_append_left hLeft, List.getElem?_append_right (by omega), hl,
      show a - addr - off = a - (addr + off) by omega]
  · simp only [hi, ↓reduceIte]
    split
    · simp only [Bytes.overlay, List.getD_eq_getElem?_getD]
      by_cases lt : a - addr < off
      · have hLeft : a - addr < (outer.take off ++ inner).length := by
          simp [hl]
          omega
        rw [List.getElem?_append_left hLeft, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt lt]
      · have hRight : (outer.take off ++ inner).length ≤ a - addr := by
          simp [hl]
          omega
        rw [List.getElem?_append_right hRight, List.getElem?_drop]
        congr 2
        simp only [List.length_append, hl]
        omega
    · rfl

/-- Memory `after` keeps the regions of `before` and changes at most bytes inside `span`. This is
proof-only evidence. -/
public structure Memory.WritesOnly (span : Span) (before after : Memory) : Prop where
  /-- memory regions are unchanged -/
  regions : after.regions = before.regions
  /-- every byte outside `span` keeps its prior value -/
  outside : ∀ a, span.contains a = false → after.bytes a = before.bytes a

/-- Writing `data` at `addr` modifies only the span `⟨addr, data.length, true⟩`, by unfolding
`Memory.writeBytes`. -/
public theorem Memory.WritesOnly.writeBytes (mem : Memory) (addr : Nat) (data : List UInt8) :
    Memory.WritesOnly ⟨addr, data.length, true⟩ mem (mem.writeBytes addr data)
    where
  regions := rfl
  outside a h := by
    simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [Memory.writeBytes, show ¬(addr ≤ a ∧ a < addr + data.length) by omega, ↓reduceIte]

/-- A `Memory.WritesOnly` update preserves every byte of any span disjoint from `span`, because
every byte of `other` lies outside `span`. -/
public theorem Memory.WritesOnly.eq_of_disjoint {span other : Span} {m₀ m₁ : Memory}
    (writes : Memory.WritesOnly span m₀ m₁) (apart : other.disjoint span = true) {a : Nat}
    (ha : other.contains a = true) : m₁.bytes a = m₀.bytes a := by
  apply writes.outside a
  simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_false_iff_not] at apart ha ⊢
  omega

/-- Reading bytes from a span disjoint from `writeBytes` returns the original bytes, by
`Memory.WritesOnly.eq_of_disjoint` across the read range. -/
public theorem Memory.readBytes_writeBytes_disjoint {mem : Memory} {addr count at_ : Nat}
    {data : List UInt8}
    (apart : Span.disjoint ⟨addr, count, true⟩ ⟨at_, data.length, true⟩ = true) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes]
  refine
    List.map_congr_left fun i hi =>
      (Memory.WritesOnly.writeBytes mem at_ data).eq_of_disjoint apart ?_
  have hLt := List.mem_range.1 hi
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-! ## Parametric tiled byte transfer algebra -/

/-- Specification of a tiled memory-writing byte transfer writing `bytes` at `dstAddr` starting
from initial memory `mem₀`. This is a mix of data and proof specification. -/
public structure TiledWrite (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- write-footprint of each piece, permitting memory writes -/
  fp : Footprint
  /-- initial memory before the transfer -/
  mem₀ : Memory
  /-- destination byte address -/
  dstAddr : Nat
  /-- full sequence of bytes to write -/
  bytes : List UInt8
  /-- Flat statements emitted for one `(offset, width)` piece -/
  body : Nat × Flat.Width → List Flat.Stmt
  /-- auxiliary register invariant preserved across pieces -/
  keep : Flat.Frame w → Prop

/-- Preconditions for `tiledWrite_unrolled`. This is proof-only evidence. -/
public structure TiledWrite.UnrolledReq (alloc : Alloc) (st : Flat.State w) (tw : TiledWrite w) :
    Prop where
  /-- the machine word width is 32 or 64 bits -/
  bits : w = 32 ∨ w = 64
  /-- every piece footprint lies inside fresh slots and memory -/
  fpLe : tw.fp.Le (Footprint.freshMem alloc.nextSlot)
  /-- starting memory equals `tw.mem₀` -/
  mem : st.mem = tw.mem₀
  /-- starting frame satisfies the auxiliary invariant -/
  keep : tw.keep st.frame

/-- Runs a tiled memory write across `count` bytes starting at byte offset `start`, threading
memory progress and any frame invariant `tw.keep` preserved by `tw.fp`, via `FlatSpec.pieces`. -/
private theorem FlatSpec.tiledWrite (tw : TiledWrite w) {start count : Nat} (hw : w = 32 ∨ w = 64)
    (hKeep : ∀ st st', FramePreserved tw.fp 0 st st' → tw.keep st.frame → tw.keep st'.frame)
    (hStep :
      ∀ o width,
        width.bytes ≤ w / 8 →
          o + width.bytes ≤ count →
          FlatSpec tw.ctx tw.fp 0
            (fun st =>
              st.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take (start + o)) ∧ tw.keep st.frame)
            (seqs (tw.body (o, width)))
            (fun st =>
              st.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take (start + o + width.bytes)))) :
    FlatSpec tw.ctx tw.fp 0
      (fun st => st.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take start) ∧ tw.keep st.frame)
      (seqs ((Lower.pieces (w / 8) count).flatMap tw.body))
      (fun st =>
        st.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take (start + count)) ∧
          tw.keep st.frame) := by
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases hw with rfl | rfl <;> simp
  let spec : TiledSpec w :=
    { ctx := tw.ctx, fp := tw.fp, wordBytes := w / 8, body := tw.body
      inv := fun c st =>
        st.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take (start + c)) ∧ tw.keep st.frame }
  have hRun :=
    FlatSpec.pieces spec (size := count) wb fun o width hle hIn =>
      FlatSpec.conseq
        (FlatSpec.frame (hStep o width hle hIn) (R := fun st => tw.keep st.frame) hKeep)
        (fun _ h => ⟨h, h.2⟩) fun _ h => ⟨by simpa [Nat.add_assoc] using h.1, h.2⟩
  simpa [spec, Nat.add_zero] using hRun

/-- Runs an unrolled tiled byte transfer via `FlatSpec.tiledWrite` from byte `0` over `tw.bytes`
and extracts an `OnlyFresh` outcome via `FlatRun.toFreshMem`. -/
public theorem tiledWrite_unrolled {alloc : Alloc} {tw : TiledWrite w}
    (req : TiledWrite.UnrolledReq alloc st tw)
    (hKeep : ∀ s₁ s₂, FramePreserved tw.fp 0 s₁ s₂ → tw.keep s₁.frame → tw.keep s₂.frame)
    (hStep :
      ∀ o width,
        width.bytes ≤ w / 8 →
          o + width.bytes ≤ tw.bytes.length →
          FlatSpec tw.ctx tw.fp 0
            (fun cur =>
              cur.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take o) ∧ tw.keep cur.frame)
            (seqs (tw.body (o, width)))
            (fun cur =>
              cur.mem = tw.mem₀.writeBytes tw.dstAddr (tw.bytes.take (o + width.bytes)))) :
    ∃ st',
      Reaches tw.ctx (seqs ((Lower.pieces (w / 8) tw.bytes.length).flatMap tw.body)) st st' ∧
        OnlyFresh alloc { st with mem := tw.mem₀.writeBytes tw.dstAddr tw.bytes } st' := by
  have hSpec :=
    FlatSpec.weaken (fp₂ := Footprint.freshMem alloc.nextSlot)
      (FlatSpec.tiledWrite tw (start := 0) (count := tw.bytes.length) req.bits hKeep
        fun o width hle hIn => by simpa only [Nat.zero_add] using hStep o width hle hIn)
      req.fpLe
  obtain ⟨final, r⟩ := hSpec st ⟨by simp [req.mem, writeBytes_nil], req.keep⟩
  have hRun :
    FlatRun tw.ctx (Footprint.freshMem alloc.nextSlot) 0
      (seqs ((Lower.pieces (w / 8) tw.bytes.length).flatMap tw.body))
      (fun cur => cur.mem = tw.mem₀.writeBytes tw.dstAddr tw.bytes) st final :=
    ⟨r.reach, r.frame, by simpa only [Nat.zero_add, List.take_length] using r.post.1⟩
  obtain ⟨st', hReach, hFresh⟩ := hRun.toFreshMem
  exact ⟨st', by simpa using hReach, hFresh⟩

/-- Specification of a looped byte transfer running a `wordLoop` over full words followed by a
tiled tail, writing `bytes` at `dstAddr` with scratch slots `[alloc.nextSlot, base)` and `nAddrs`
consecutive working address slots starting at `base`. This is a mix of data and proof
specification. -/
private structure TiledLoop (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- allocator state before the transfer -/
  alloc : Alloc
  /-- starting Flat state -/
  st : Flat.State w
  /-- initial frame holding the initialized working address slots -/
  initFr : Flat.Frame w
  /-- first working address slot, with `alloc.nextSlot ≤ base` -/
  base : Nat
  /-- number of consecutive working address slots -/
  nAddrs : Nat
  /-- initial memory before the transfer -/
  mem₀ : Memory
  /-- destination byte address -/
  dstAddr : Nat
  /-- full byte sequence written by the transfer -/
  bytes : List UInt8
  /-- setup statements initializing the working address slots -/
  pre : List Flat.Stmt
  /-- Flat statements emitted for one `(offset, width)` piece -/
  body : Nat × Flat.Width → List Flat.Stmt
  /-- word width is 32 or 64 bits -/
  bits : w = 32 ∨ w = 64
  /-- working address slots start at or above `alloc.nextSlot` -/
  baseGe : alloc.nextSlot ≤ base
  /-- transferred byte count fits in `2 ^ w` -/
  sizeLt : bytes.length ≤ 2 ^ w
  /-- Hoare spec for the setup moves -/
  preSpec :
    FlatSpec ctx (Footprint.freshMem alloc.nextSlot) 0 (fun cur => cur = st) (seqs pre)
      (fun cur =>
        cur.mem = mem₀ ∧ ∀ a ∈ List.range' base nAddrs, cur.frame.slots a = initFr.slots a)
  /-- Hoare spec for one `(o, width)` piece at word iteration `i` -/
  step :
    ∀ i o width,
      width.bytes ≤ w / 8 →
        w / 8 * i + o + width.bytes ≤ bytes.length →
        FlatSpec ctx ⟨fun s => alloc.nextSlot ≤ s ∧ s < base, true⟩ 0
          (fun cur =>
            cur.mem = mem₀.writeBytes dstAddr (bytes.take (w / 8 * i + o)) ∧
              ∀ a ∈ List.range' base nAddrs,
                cur.frame.slots a = BitVec.ofNat w ((initFr.slots a).toNat + w / 8 * i))
          (seqs (body (o, width)))
          (fun cur => cur.mem = mem₀.writeBytes dstAddr (bytes.take (w / 8 * i + o + width.bytes)))

/-- Loop invariant after `i` full-word iterations of `tl`. -/
private def TiledLoop.stateAt (tl : TiledLoop w) (i : Nat) (cur : Flat.State w) : Prop :=
  cur.mem = tl.mem₀.writeBytes tl.dstAddr (tl.bytes.take (w / 8 * i)) ∧
    ∀ a ∈ List.range' tl.base tl.nAddrs,
      cur.frame.slots a = BitVec.ofNat w ((tl.initFr.slots a).toNat + w / 8 * i)

/-- Underlying `LoopCountSpec` for the full-word loop phase of `tl`. -/
private def TiledLoop.toLoopCount (tl : TiledLoop w) : LoopCountSpec w :=
  { ctx := tl.ctx, fp := Footprint.freshMem tl.alloc.nextSlot, bodyCost := 1
    cnt := tl.base + tl.nAddrs, test := tl.base + tl.nAddrs + 1
    count := tl.bytes.length / (w / 8)
    body :=
      [.tick 1, seqs (tl.body (0, if w / 8 = 8 then .w8 else .w4))] ++
        (List.range' tl.base tl.nAddrs).map fun a => .bin a .add (.slot a) (.imm (w / 8))
    inv := tl.stateAt }

/-- Single-iteration body step for `TiledLoop.run`, composing `.tick 1`, one word piece, and
`FlatSpec.advance`. -/
private theorem TiledLoop.bodyStep (tl : TiledLoop w) {i : Nat}
    (hi : i < tl.bytes.length / (w / 8)) :
    FlatSpec tl.ctx (Footprint.freshMem tl.alloc.nextSlot) 1
      (fun cur => tl.stateAt i cur ∧ cur.frame.slots (tl.base + tl.nAddrs) = BitVec.ofNat w i)
      (seqs tl.toLoopCount.body)
      (fun cur =>
        tl.stateAt (i + 1) cur ∧ cur.frame.slots (tl.base + tl.nAddrs) = BitVec.ofNat w i) := by
  intro cur h
  have hBits := tl.bits
  have hBaseGe := tl.baseGe
  have hWBytes : (if w / 8 = 8 then Flat.Width.w8 else .w4).bytes = w / 8 := by
    rcases hBits with rfl | rfl <;> decide
  have hIn : w / 8 * i + 0 + w / 8 ≤ tl.bytes.length := by rcases hBits with rfl | rfl <;> omega
  let slotAt : Nat → Word w := fun a => BitVec.ofNat w ((tl.initFr.slots a).toNat + w / 8 * i)
  let s0 := { cur with cost := cur.cost + 1 }
  obtain ⟨s1, r1⟩ :=
    tl.step i 0 (if w / 8 = 8 then .w8 else .w4) (by omega) (by omega) s0
      ⟨by simpa only [s0, Nat.add_zero] using h.1.1, h.1.2⟩
  obtain ⟨s2, r2⟩ :=
    FlatSpec.advance (ctx := tl.ctx) (step := w / 8) List.nodup_range' slotAt s1 fun a ha => by
      have := List.mem_range'.1 ha
      exact (r1.frame.slots a (by omega)).trans (h.1.2 a ha)
  have hFr1 :=
    r1.frame.mono (fp₂ := Footprint.freshMem tl.alloc.nextSlot) ⟨fun _ hk => hk.1, id⟩ rfl
  have hFr2 :=
    r2.frame.mono (fp₂ := Footprint.freshMem tl.alloc.nextSlot)
      ⟨fun a ha => by
        have := List.mem_range'.1 ha
        simp only [Footprint.freshMem]
        omega, fun hF => by cases hF⟩
      rfl
  refine
    ⟨s2, Reaches.seqs_cons (Reaches.tick cur 1) (Reaches.seqs_cons r1.reach r2.reach),
      ⟨fun k hk => (hFr2.slots k hk).trans (hFr1.slots k hk), hFr2.dataAddr.trans hFr1.dataAddr,
        (fun hF => by cases hF), hFr2.world.trans hFr1.world, by rw [hFr2.cost, hFr1.cost]⟩,
      ⟨by
        rw [r2.frame.mem rfl]
        simpa only [Nat.add_zero, hWBytes, Nat.mul_add, Nat.mul_one] using r1.post, fun a ha => by
        rw [r2.post a ha]
        simp only [slotAt, BitVec.ofNat_add_ofNat, Nat.mul_succ, Nat.add_assoc]⟩,
      (r2.frame.slots _
            (by
              simp only [List.mem_range']
              omega)).trans
        ((r1.frame.slots _ (by omega)).trans h.2)⟩

/-- Establishes `LoopCountReq` for `tl.toLoopCount`. -/
private theorem TiledLoop.loopReq (tl : TiledLoop w) : LoopCountReq tl.toLoopCount := by
  have hBits := tl.bits
  have hBaseGe := tl.baseGe
  have hSizeLt := tl.sizeLt
  exact
    { cntNeTest := show tl.base + tl.nAddrs ≠ tl.base + tl.nAddrs + 1 by omega
      cntMod := show tl.alloc.nextSlot ≤ tl.base + tl.nAddrs by omega
      testMod := show tl.alloc.nextSlot ≤ tl.base + tl.nAddrs + 1 by omega
      countLt := show tl.bytes.length / (w / 8) < 2 ^ w by rcases hBits with rfl | rfl <;> omega
      invIndep := fun i cur k v _ hk hInv =>
        ⟨hInv.1, fun a ha => by
          have := List.mem_range'.1 ha
          dsimp only [TiledLoop.toLoopCount] at hk
          simp [Frame.set_slots, show a ≠ k by omega, hInv.2 a ha]⟩
      step := fun i hi => tl.bodyStep hi }

/-- Executes setup moves, full-word `FlatSpec.loopCount`, and tiled tail for `tl`, extracting an
`OnlyFresh` outcome with cost `tl.bytes.length / (w / 8)`. -/
private theorem TiledLoop.run (tl : TiledLoop w) :
    ∃ st',
      Reaches tl.ctx
          (seqs
            (tl.pre ++ [seqs [.mov (tl.base + tl.nAddrs) (.imm 0), tl.toLoopCount.stmt]] ++
              (Lower.pieces (w / 8) (tl.bytes.length % (w / 8))).flatMap tl.body))
          tl.st { st' with cost := st'.cost + tl.bytes.length / (w / 8) } ∧
        OnlyFresh tl.alloc { tl.st with mem := tl.mem₀.writeBytes tl.dstAddr tl.bytes } st' := by
  have hBaseGe := tl.baseGe
  let words := tl.bytes.length / (w / 8)
  obtain ⟨s0, r0⟩ := tl.preSpec tl.st rfl
  let s1 := { s0 with frame := s0.frame.set (tl.base + tl.nAddrs) 0 }
  obtain ⟨s2, r2⟩ :=
    FlatSpec.loopCount tl.loopReq s1
      ⟨⟨by simp [s1, r0.post.1, writeBytes_nil], fun a ha => by
          have := List.mem_range'.1 ha
          simp [s1, Frame.set_slots, show a ≠ tl.base + tl.nAddrs by omega, r0.post.2 a ha]⟩,
        by simp [s1, TiledLoop.toLoopCount]⟩
  let tw : TiledWrite w :=
    { ctx := tl.ctx, fp := ⟨fun s => tl.alloc.nextSlot ≤ s ∧ s < tl.base, true⟩, mem₀ := tl.mem₀
      dstAddr := tl.dstAddr, bytes := tl.bytes, body := tl.body
      keep := fun fr =>
        ∀ a ∈ List.range' tl.base tl.nAddrs,
          fr.slots a = BitVec.ofNat w ((tl.initFr.slots a).toNat + w / 8 * words) }
  obtain ⟨s3, r3⟩ :=
    FlatSpec.tiledWrite tw (start := w / 8 * words) (count := tl.bytes.length % (w / 8)) tl.bits
      (fun _ _ hFr hK a ha => by
        have := List.mem_range'.1 ha
        rw [hFr.slots a (by omega)]
        exact hK a ha)
      (fun o width hle hIn => by
        have hDivMod : w / 8 * words + tl.bytes.length % (w / 8) = tl.bytes.length :=
          Nat.div_add_mod tl.bytes.length (w / 8)
        exact tl.step words o width hle (by omega))
      s2 r2.post.1
  have hReach :
    Reaches tl.ctx
      (seqs
        (tl.pre ++ [seqs [.mov (tl.base + tl.nAddrs) (.imm 0), tl.toLoopCount.stmt]] ++
          (Lower.pieces (w / 8) (tl.bytes.length % (w / 8))).flatMap tl.body))
      tl.st s3 := by
    simpa only [List.append_assoc, List.singleton_append] using
      Reaches.seqs_append r0.reach
        (Reaches.seqs_cons
          (Reaches.seqs_cons (Reaches.mov s0 (tl.base + tl.nAddrs) (.imm 0))
            (by simpa [seqs, s1, Flat.Operand.eval, TiledLoop.toLoopCount] using r2.reach))
          r3.reach)
  have hFr3 := r3.frame.mono (fp₂ := Footprint.freshMem tl.alloc.nextSlot) ⟨fun _ h => h.1, id⟩ rfl
  have hFr : FramePreserved (Footprint.freshMem tl.alloc.nextSlot) words tl.st s3 :=
    ⟨fun k hk => by
      have hNot : k ≠ tl.base + tl.nAddrs := by
        simp only [Footprint.freshMem] at hk
        omega
      rw [hFr3.slots k hk, r2.frame.slots k hk, set_slots_ne hNot, r0.frame.slots k hk],
      hFr3.dataAddr.trans (r2.frame.dataAddr.trans r0.frame.dataAddr), (fun hF => by cases hF),
      hFr3.world.trans (r2.frame.world.trans r0.frame.world), by
      rw [hFr3.cost, r2.frame.cost, r0.frame.cost]
      simp [TiledLoop.toLoopCount, words]⟩
  exact
    FlatRun.toFreshMem
      ⟨hReach, hFr, by simpa only [tw, words, Nat.div_add_mod, List.take_length] using r3.post.1⟩

/-- Resolves a working address slot advanced by `step * i` without wrapping below `2 ^ w`. -/
private theorem addr_at {w base off step i bound : Nat} {val : Word w}
    (hVal : val = BitVec.ofNat w (base + step * i)) (hBase : base + off + bound ≤ 2 ^ w)
    (hi : step * i < bound) : val.toNat + off = base + off + step * i := by
  rw [hVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Any byte count `n` up to a machine word satisfies `256 ^ n ≤ 2 ^ w` when `w` is 32 or 64, by
`Nat.pow_mul` and `Nat.pow_le_pow_right`. -/
public theorem pow256_le_pow2 {w : Nat} (hw : w = 32 ∨ w = 64) {n : Nat} (hn : n ≤ w / 8) :
    (256 : Nat) ^ n ≤ 2 ^ w := by
  rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by rcases hw with rfl | rfl <;> omega)

/-! ## `copyBytes` -/

/-- A copy of `size` bytes from `src` to `dst` in the memory `mem` before it. This is data. -/
public structure ByteCopy where
  /-- the first byte copied -/
  src : Nat
  /-- where the first byte goes -/
  dst : Nat
  /-- the number of bytes -/
  size : Nat
  /-- the memory before the copy -/
  mem : Memory

/-- What a copy needs so that both runs fit below `2 ^ w`, the source is readable, the destination
is writable, and they share no byte or are the same run. This is proof-only evidence. -/
public structure ByteCopy.Ok (w : Nat) (copy : ByteCopy) : Prop where
  /-- the source ends below `2 ^ w` -/
  srcFits : copy.src + copy.size ≤ 2 ^ w
  /-- the destination ends below `2 ^ w` -/
  dstFits : copy.dst + copy.size ≤ 2 ^ w
  /-- the source is readable -/
  readable : copy.mem.readable copy.src copy.size = true
  /-- the destination is writable -/
  writable : copy.mem.writable copy.dst copy.size = true
  /-- the runs share no byte, or are the same run, which a copy leaves as it was -/
  apart : copy.src + copy.size ≤ copy.dst ∨ copy.dst + copy.size ≤ copy.src ∨ copy.src = copy.dst

/-- The memory once the first `count` bytes are copied. -/
@[expose]
public def ByteCopy.after (copy : ByteCopy) (count : Nat) : Memory :=
  copy.mem.writeBytes copy.dst (copy.mem.readBytes copy.src count)

/-- The slots and offsets `copyBytes` copies between, where the source address is in slot `src`
plus `srcOffset` and the destination address is in slot `dst` plus `dstOffset`. This is data. -/
public structure CopySlots where
  /-- the slot of the source address -/
  src : Nat
  /-- the offset from it -/
  srcOffset : Nat
  /-- the slot of the destination address -/
  dst : Nat
  /-- the offset from it -/
  dstOffset : Nat

/-- What `copyBytes` needs of the state it runs from. This is proof-only evidence. -/
public structure CopySlots.Ready {w : Nat} (alloc : Alloc) (st : Flat.State w) (slots : CopySlots)
    (copy : ByteCopy) : Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the source's slot was allocated before -/
  srcBelow : slots.src < alloc.nextSlot
  /-- the destination's slot was allocated before -/
  dstBelow : slots.dst < alloc.nextSlot
  /-- the copy is one that can be made -/
  ok : copy.Ok w
  /-- it is made from the state's memory -/
  mem : st.mem = copy.mem
  /-- the source address -/
  srcAt : (st.frame.slots slots.src).toNat + slots.srcOffset = copy.src
  /-- the destination address -/
  dstAt : (st.frame.slots slots.dst).toNat + slots.dstOffset = copy.dst

/-- Postcondition of `copyBytes_reaches` stating that the work budget covers `charged`, the copy
code reaches `st'` with `charged` extra cost, and only fresh slots and the destination bytes
changed. This is proof-only evidence. -/
public abbrev CopyBytesOutcome {w : Nat} (ctx : Flat.Ctx w) (alloc after : Alloc) (copy : ByteCopy)
    (code : Flat.Stmt) (st st' : Flat.State w) (charged : Nat) : Prop :=
  alloc.work + charged ≤ after.work ∧
    Reaches ctx code st { st' with cost := st'.cost + charged } ∧
    OnlyFresh alloc { st with mem := copy.after copy.size } st'

/-- Preconditions for a single load-store piece in `copyBytes_piece`. This is proof-only
evidence. -/
private structure CopyPieceReq (w : Nat) (copy : ByteCopy) (slots : CopySlots) (temp start o : Nat)
    (width : Flat.Width) : Prop where
  /-- the full byte copy is valid -/
  ok : copy.Ok w
  /-- the piece lies inside the copied span -/
  inside : start + o + width.bytes ≤ copy.size
  /-- `width` bytes fit inside a `w`-bit word -/
  powLe : (256 : Nat) ^ width.bytes ≤ 2 ^ w
  /-- the destination address slot differs from the temporary slot -/
  dstNeTemp : slots.dst ≠ temp

/-- Single load-store piece Hoare step for `copyBytes`. -/
private theorem copyBytes_piece {copy : ByteCopy} {slots : CopySlots} {temp start o : Nat}
    {width : Flat.Width} (req : CopyPieceReq w copy slots temp start o width) :
    FlatSpec ctx ⟨fun k => k = temp, true⟩ 0
      (fun cur =>
        cur.mem =
            copy.mem.writeBytes copy.dst
              ((copy.mem.readBytes copy.src copy.size).take (start + o)) ∧
          (cur.frame.slots slots.src).toNat + slots.srcOffset = copy.src + start ∧
          (cur.frame.slots slots.dst).toNat + slots.dstOffset = copy.dst + start)
      (seqs
        [.load temp width (.slot slots.src) (slots.srcOffset + o),
          .store width (.slot slots.dst) (slots.dstOffset + o) (.slot temp)])
      (fun cur =>
        cur.mem =
          copy.mem.writeBytes copy.dst
            ((copy.mem.readBytes copy.src copy.size).take (start + o + width.bytes))) := by
  intro cur h
  have ok := req.ok
  have hInside := req.inside
  have hSrcFits := ok.srcFits
  have hDstFits := ok.dstFits
  have hPos := Width.bytes_pos width
  have hReadSame :
    cur.mem.readBytes (copy.src + (start + o)) width.bytes =
      copy.mem.readBytes (copy.src + (start + o)) width.bytes := by
    rw [h.1, readBytes_take (by omega),
      readBytes_writeBytes_apart _ _
        (by
          rw [readBytes_length]
          rcases ok.apart with hA | hA | hA <;> omega)]
  have hLoad :=
    Reaches.load (ctx := ctx) (st := cur) (dst := temp) (width := width) (base := .slot slots.src)
      (offset := slots.srcOffset + o) (addr := copy.src + (start + o))
      (by
        rw [Flat.Operand.eval]
        exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by
        rw [h.1, readable_writeBytes]
        exact readable_within ok.readable (by omega))
  let word := BitVec.ofNat w (cur.mem.readNat (copy.src + (start + o)) width.bytes)
  have hStore :=
    Reaches.store (ctx := ctx) (st := { cur with frame := cur.frame.set temp word }) (width :=
      width) (base := .slot slots.dst) (offset := slots.dstOffset + o) (src := .slot temp) (addr :=
      copy.dst + (start + o))
      (by
        simp only [Flat.Operand.eval, Frame.set_slots, req.dstNeTemp, ↓reduceIte]
        exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by
        rw [h.1, writable_writeBytes]
        exact writable_within ok.writable (by omega))
  have hSmall := bytesToNat_lt (copy.mem.readBytes (copy.src + (start + o)) width.bytes)
  rw [readBytes_length] at hSmall
  have hLtW := Nat.lt_of_lt_of_le hSmall req.powLe
  have hBack := natBytes_bytesToNat (copy.mem.readBytes (copy.src + (start + o)) width.bytes)
  rw [readBytes_length] at hBack
  have hStep :=
    writeNat_take_step (mem := copy.mem) (dstAddr := copy.dst) (k := start + o) (len := width.bytes)
      (val := Layout.bytesToNat (copy.mem.readBytes (copy.src + (start + o)) width.bytes)) (bytes :=
      copy.mem.readBytes copy.src copy.size)
      (by
        rw [readBytes_length]
        omega)
      (by rw [hBack, readBytes_drop_take (by omega)])
  refine
    ⟨_, Reaches.seqs_cons hLoad hStore,
      ⟨fun k hk => set_slots_ne hk, rfl, (fun hF => by cases hF), rfl, rfl⟩, ?_⟩
  simp only [word, Flat.Operand.eval, Frame.set_slots, ↓reduceIte, readNat_eq_bytesToNat, hReadSame,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLtW]
  rw [h.1]
  exact hStep

/-- Loop branch of `copyBytes_reaches` when `copy.size` exceeds `unrollLimit`, instantiating
`TiledLoop.run`. -/
private theorem copyBytes_loop_reaches {alloc : Alloc} {slots : CopySlots} {copy : ByteCopy}
    (ready : slots.Ready alloc st copy) (hBig : ¬copy.size ≤ unrollLimit) :
    ∃ code after,
      copyBytes (w / 8) copy.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
          .ok (code, after) ∧
        ∃ st' charged, CopyBytesOutcome ctx alloc after copy code st st' charged := by
  have hBits := ready.bits
  have hSrcFits := ready.ok.srcFits
  have hDstFits := ready.ok.dstFits
  have hSrcAt := ready.srcAt
  have hDstAt := ready.dstAt
  have hAcc : accessOf (w / 8) = pure (if w / 8 = 8 then Flat.Width.w8 else .w4) := by
    rcases hBits with rfl | rfl <;> rfl
  let N := alloc.nextSlot
  let initFr :=
    (st.frame.set (N + 1) (st.frame.slots slots.src)).set (N + 1 + 1) (st.frame.slots slots.dst)
  let tl : TiledLoop w :=
    { ctx := ctx, alloc := alloc, st := st, initFr := initFr, base := N + 1, nAddrs := 2
      mem₀ := copy.mem, dstAddr := copy.dst, bytes := copy.mem.readBytes copy.src copy.size
      pre := [.mov (N + 1) (.slot slots.src), .mov (N + 1 + 1) (.slot slots.dst)]
      body := fun x =>
        [.load N x.2 (.slot (N + 1)) (slots.srcOffset + x.1),
          .store x.2 (.slot (N + 1 + 1)) (slots.dstOffset + x.1) (.slot N)]
      bits := hBits, baseGe := Nat.le_succ _
      sizeLt := by
        rw [readBytes_length]
        omega
      preSpec :=
        FlatSpec.of_isPure rfl
          (fun d hd => by
            simp only [seqs, pureWrites, List.mem_append, List.mem_singleton,
              Footprint.freshMem] at hd ⊢
            omega)
          fun cur hEq => by
          subst hEq
          have hDstNeS : slots.dst ≠ N + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt ready.dstBelow)
          exact ⟨ready.mem, fun _ _ => by simp [seqs, runPure, Flat.Operand.eval, hDstNeS, initFr]⟩
      step := fun i o width hle hIn => by
        rw [readBytes_length] at hIn
        have hP :=
          FlatSpec.weaken (fp₂ := ⟨fun s => N ≤ s ∧ s < N + 1, true⟩)
            (copyBytes_piece (ctx := ctx) (copy := copy) (slots :=
              ⟨N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset⟩) (temp := N) (start := w / 8 * i)
              (o := o) (width := width)
              ⟨ready.ok, hIn, pow256_le_pow2 hBits hle, show N + 1 + 1 ≠ N by omega⟩)
            ⟨fun _ (hk : _ = N) => by omega, id⟩
        refine FlatSpec.conseq hP (fun cur h => ?_) fun _ h => h
        have hS := h.2 (N + 1) (by simp)
        have hD := h.2 (N + 1 + 1) (by simp)
        have hPos := Width.bytes_pos width
        simp only [initFr, Frame.set_slots, show N + 1 ≠ N + 1 + 1 by omega, ↓reduceIte] at hS hD
        dsimp only
        exact
          ⟨h.1, (addr_at (bound := copy.size) hS (by omega) (by omega)).trans (by omega),
            (addr_at (bound := copy.size) hD (by omega) (by omega)).trans (by omega)⟩ }
  obtain ⟨st', hReach, hFresh⟩ := tl.run
  simp only [copyBytes, hBig, ↓reduceIte, hAcc, M.bind_ok, freshSlot_ok, wordLoop, addWork_ok,
    M.pure_ok, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_const]
  exact
    ⟨st', copy.size / (w / 8), by simp, by
      simpa only [tl, N, TiledLoop.toLoopCount, LoopCountSpec.stmt, readBytes_length,
        List.range'_succ, List.range'_zero, List.cons_append, List.nil_append, List.append_assoc,
        Nat.add_zero] using hReach,
      hFresh⟩

/-- `copyBytes` writes the source's bytes over the destination and changes no slot allocated
before it, copying a long run's words in a `wordLoop` first and small runs via `TiledWrite`. -/
public theorem copyBytes_reaches {alloc after : Alloc} {slots : CopySlots} {copy : ByteCopy}
    {code : Flat.Stmt}
    (lowered :
      copyBytes (w / 8) copy.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
        .ok (code, after))
    (ready : slots.Ready alloc st copy) :
    ∃ st' charged, CopyBytesOutcome ctx alloc after copy code st st' charged := by
  by_cases hSmall : copy.size ≤ unrollLimit
  · simp only [copyBytes, hSmall, ↓reduceIte] at lowered
    have hF := freshSlot_bind_ok lowered
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hF
    let N := alloc.nextSlot
    let tw : TiledWrite w :=
      { ctx := ctx, fp := ⟨fun k => k = N, true⟩, mem₀ := copy.mem, dstAddr := copy.dst
        bytes := copy.mem.readBytes copy.src copy.size
        body := fun x =>
          [.load N x.2 (.slot slots.src) (slots.srcOffset + x.1),
            .store x.2 (.slot slots.dst) (slots.dstOffset + x.1) (.slot N)]
        keep := fun fr =>
          (fr.slots slots.src).toNat + slots.srcOffset = copy.src ∧
            (fr.slots slots.dst).toNat + slots.dstOffset = copy.dst }
    obtain ⟨st', hReach, hFresh⟩ :=
      tiledWrite_unrolled (alloc := alloc) (st := st) (tw := tw)
        ⟨ready.bits,
          ⟨fun k hk => by
            simp only [Footprint.freshMem, tw] at hk ⊢
            omega, id⟩,
          ready.mem, ready.srcAt, ready.dstAt⟩
        (fun _ _ hFr hK => by
          dsimp only [tw] at hK ⊢
          rw [hFr.slots slots.src (Nat.ne_of_lt ready.srcBelow),
            hFr.slots slots.dst (Nat.ne_of_lt ready.dstBelow)]
          exact hK)
        fun o width hle hIn => by
        rw [show tw.bytes.length = copy.size from readBytes_length _ _ _] at hIn
        have hP :=
          copyBytes_piece (ctx := ctx) (copy := copy) (slots := slots) (temp := N) (start := 0)
            (o := o) (width := width)
            ⟨ready.ok, by omega, pow256_le_pow2 ready.bits hle, Nat.ne_of_lt ready.dstBelow⟩
        exact
          FlatSpec.conseq hP
            (fun _ h => ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩) fun _ h =>
            by simpa using h
    rw [show tw.bytes.length = copy.size from readBytes_length _ _ _] at hReach
    exact ⟨st', 0, by simp, by simpa using hReach, hFresh⟩
  · obtain ⟨code', after', hLoop⟩ := copyBytes_loop_reaches ready hSmall
    obtain ⟨rfl, rfl⟩ : code' = code ∧ after' = after := by simpa using hLoop.1.symm.trans lowered
    exact hLoop.2

/-! ## `zeroBytes` -/

/-- What `zeroBytes` needs of the state it runs from, ensuring the address slot was allocated
before and the run does not wrap and may be written. This is proof-only evidence. -/
public structure ZeroReady {w : Nat} (alloc : Alloc) (st : Flat.State w) (size dst offset : Nat) :
    Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the address slot was allocated before -/
  below : dst < alloc.nextSlot
  /-- the run, if it has any bytes, ends at most at `2 ^ w` -/
  fits : 0 < size → (st.frame.slots dst).toNat + offset + size ≤ 2 ^ w
  /-- the run may be written -/
  writable : st.mem.writable ((st.frame.slots dst).toNat + offset) size = true

/-- Postcondition of `zeroBytes_reaches` stating that the work budget covers `charged`, the code
reaches `st'` with `charged` extra cost, and only fresh slots and the zeroed bytes changed. This
is proof-only evidence. -/
public structure ZeroBytesOutcome {w : Nat} (ctx : Flat.Ctx w) (alloc after : Alloc)
    (size dst offset : Nat) (code : Flat.Stmt) (st st' : Flat.State w) (charged : Nat) : Prop where
  /-- the allocation state's work counter covers `charged` -/
  workFits : alloc.work + charged ≤ after.work
  /-- `code` reaches `st'` with `charged` extra cost -/
  reaches : Reaches ctx code st { st' with cost := st'.cost + charged }
  /-- only fresh slots and the zeroed destination bytes changed -/
  fresh :
    OnlyFresh alloc
      { st with mem := st.mem.writeBytes ((st.frame.slots dst).toNat + offset) (Layout.zeros size) }
      st'

/-- Single store-zero piece Hoare step for `zeroBytes`. -/
private theorem zeroBytes_piece {mem₀ : Memory} {dstAddr size baseSlot offset start o : Nat}
    {width : Flat.Width} (hFits : 0 < size → dstAddr + size ≤ 2 ^ w)
    (hWritable : mem₀.writable dstAddr size = true) (hInside : start + o + width.bytes ≤ size) :
    FlatSpec ctx ⟨fun _ => False, true⟩ 0
      (fun cur =>
        cur.mem = mem₀.writeBytes dstAddr ((Layout.zeros size).take (start + o)) ∧
          (cur.frame.slots baseSlot).toNat + offset = dstAddr + start)
      (.store width (.slot baseSlot) (offset + o) (.imm 0))
      (fun cur =>
        cur.mem =
          mem₀.writeBytes dstAddr ((Layout.zeros size).take (start + o + width.bytes))) := by
  intro cur h
  have hPos := Width.bytes_pos width
  have hFitsAll := hFits (by omega)
  have hStore :=
    Reaches.store (ctx := ctx) (st := cur) (width := width) (base := .slot baseSlot) (offset :=
      offset + o) (src := .imm 0) (addr := dstAddr + (start + o))
      (by
        rw [Flat.Operand.eval]
        exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by
        rw [h.1, writable_writeBytes]
        exact writable_within hWritable (by omega))
  have hStep :=
    writeNat_take_step (mem := mem₀) (dstAddr := dstAddr) (k := start + o) (len := width.bytes)
      (val := 0) (bytes := Layout.zeros size)
      (by
        simp only [Layout.zeros, List.length_replicate]
        omega)
      (by
        have hZeroBytes : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
          cases width <;> decide
        rw [hZeroBytes]
        simp [Layout.zeros, List.drop_replicate, List.take_replicate,
          Nat.min_eq_left (by omega : width.bytes ≤ size - (start + o))])
  exact
    ⟨_, hStore, ⟨fun _ _ => rfl, rfl, (fun hF => by cases hF), rfl, rfl⟩, by
      simpa [h.1, Flat.Operand.eval, BitVec.toNat_ofNat] using hStep⟩

/-- Loop branch of `zeroBytes_reaches` when `size` exceeds `unrollLimit`, instantiating
`TiledLoop.run`. -/
private theorem zeroBytes_loop_reaches {alloc after : Alloc} {size dst offset : Nat}
    {code : Flat.Stmt} (ready : ZeroReady alloc st size dst offset) (hBig : ¬size ≤ unrollLimit)
    (lowered : zeroBytes (w / 8) size dst offset alloc = .ok (code, after)) :
    ∃ st' charged, ZeroBytesOutcome ctx alloc after size dst offset code st st' charged := by
  have hBits := ready.bits
  have hAcc : accessOf (w / 8) = pure (if w / 8 = 8 then Flat.Width.w8 else .w4) := by
    rcases hBits with rfl | rfl <;> rfl
  simp only [zeroBytes, hBig, ↓reduceIte, hAcc, M.bind_ok, freshSlot_ok, wordLoop, addWork_ok,
    M.pure_ok, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_const] at lowered
  obtain ⟨rfl, rfl⟩ := lowered
  have hSizePos : 0 < size := by
    simp only [unrollLimit] at hBig
    omega
  have hFits := ready.fits hSizePos
  let N := alloc.nextSlot
  let dstAddr := (st.frame.slots dst).toNat + offset
  let initFr := st.frame.set N (st.frame.slots dst)
  let tl : TiledLoop w :=
    { ctx := ctx, alloc := alloc, st := st, initFr := initFr, base := N, nAddrs := 1
      mem₀ := st.mem, dstAddr := dstAddr, bytes := Layout.zeros size, pre := [.mov N (.slot dst)]
      body := fun x => [Flat.Stmt.store x.2 (.slot N) (offset + x.1) (.imm 0)]
      bits := hBits, baseGe := Nat.le_refl alloc.nextSlot
      sizeLt := by
        simp only [Layout.zeros_length]
        omega
      preSpec :=
        FlatSpec.conseq (FlatSpec.mov (by simp [Footprint.freshMem, N]))
          (fun cur hEq => by
            subst hEq
            exact
              ⟨rfl, fun a ha => by
                simp only [List.range'_succ, List.range'_zero, List.mem_singleton] at ha
                subst ha
                simp [initFr, Flat.Operand.eval, Frame.set_slots]⟩)
          fun _ h => h
      step := fun i o width _ hIn => by
        rw [Layout.zeros_length] at hIn
        have hP :=
          FlatSpec.weaken (fp₂ := ⟨fun s => N ≤ s ∧ s < N, true⟩)
            (zeroBytes_piece (ctx := ctx) (mem₀ := st.mem) (dstAddr := dstAddr) (size := size)
              (baseSlot := N) (offset := offset) (start := w / 8 * i) (o := o) (width := width)
              ready.fits ready.writable hIn)
            ⟨fun _ h => h.elim, id⟩
        refine FlatSpec.conseq hP (fun cur h => ?_) fun _ h => h
        have hD := h.2 N (by simp)
        have hPos := Width.bytes_pos width
        simp only [initFr, Frame.set_slots, ↓reduceIte] at hD
        exact ⟨h.1, addr_at hD (by omega) (by omega)⟩ }
  obtain ⟨st', hReach, hFresh⟩ := tl.run
  exact
    ⟨st', size / (w / 8),
      ⟨by simp, by
        simpa only [tl, N, TiledLoop.toLoopCount, LoopCountSpec.stmt, Layout.zeros_length,
          List.range'_succ, List.range'_zero, List.cons_append, List.nil_append, List.append_assoc,
          List.map_eq_flatMap, Nat.add_zero, seqs] using hReach,
        hFresh⟩⟩

/-- `zeroBytes` writes zeros over its run and changes no slot allocated before it, zeroing a
long run's words in a `wordLoop` first and small runs via `TiledWrite`. -/
public theorem zeroBytes_reaches {alloc after : Alloc} {size dst offset : Nat} {code : Flat.Stmt}
    (lowered : zeroBytes (w / 8) size dst offset alloc = .ok (code, after))
    (ready : ZeroReady alloc st size dst offset) :
    ∃ st' charged, ZeroBytesOutcome ctx alloc after size dst offset code st st' charged := by
  by_cases hSmall : size ≤ unrollLimit
  · simp only [zeroBytes, hSmall, ↓reduceIte, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    let dstAddr := (st.frame.slots dst).toNat + offset
    let tw : TiledWrite w :=
      { ctx := ctx, fp := ⟨fun _ => False, true⟩, mem₀ := st.mem, dstAddr := dstAddr
        bytes := Layout.zeros size
        body := fun x => [Flat.Stmt.store x.2 (.slot dst) (offset + x.1) (.imm 0)]
        keep := fun fr => (fr.slots dst).toNat + offset = dstAddr }
    obtain ⟨st', hReach, hFresh⟩ :=
      tiledWrite_unrolled (alloc := alloc) (st := st) (tw := tw)
        ⟨ready.bits, ⟨fun _ h => h.elim, id⟩, rfl, rfl⟩
        (fun _ _ hFr hK => by
          dsimp only [tw] at hK ⊢
          rw [hFr.slots dst id]
          exact hK)
        fun o width _ hIn => by
        rw [show tw.bytes.length = size from Layout.zeros_length size] at hIn
        have hP :=
          zeroBytes_piece (ctx := ctx) (mem₀ := st.mem) (dstAddr := dstAddr) (size := size)
            (baseSlot := dst) (offset := offset) (start := 0) (o := o) (width := width) ready.fits
            ready.writable (by omega)
        exact
          FlatSpec.conseq hP (fun _ h => ⟨by simpa using h.1, by simpa using h.2⟩) fun _ h => by
            simpa using h
    rw [show tw.bytes.length = size from Layout.zeros_length size, ← List.map_eq_flatMap] at hReach
    exact ⟨st', 0, ⟨by simp, by simpa using hReach, hFresh⟩⟩
  · exact zeroBytes_loop_reaches ready hSmall lowered

end Millipede.Lower.Sim
