module

public import Millipede.Compile.LowerSimFresh

/-!
# Straight-line code over bytes

`bytesToWord_reaches` shows that `bytesToWord` leaves the little-endian number of a run of bytes
in its slot, and `copyBytes_reaches` that `copyBytes` writes the source's bytes over the
destination, piece by piece or in a Flat loop over its words, each changing nothing else but
temporaries. Both rest on `Reaches`, some run of a statement that falls through.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Runs that fall through -/

/-- Some run of the Flat statement `code` from `st` falls through to `st'`. -/
def Reaches {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st st' : Flat.State w) : Prop :=
  ∃ fuel, Flat.exec ctx fuel code st = .normal st'

variable {w : Nat} {ctx : Flat.Ctx w} {st st' mid : Flat.State w} {out : Flat.Outcome w}
  {a b s : Flat.Stmt}

theorem Reaches.seq (first : Reaches ctx a st mid) (second : Reaches ctx b mid st') : Reaches ctx
    (.seq a b) st st' :=
  let ⟨_, e₁⟩ := first; let ⟨_, e₂⟩ := second; ⟨_, exec_seq_normal e₁ e₂ (by simp)⟩

theorem Reaches.skip (st : Flat.State w) : Reaches ctx .skip st st := ⟨1, rfl⟩

theorem Reaches.skip_inv : Reaches ctx .skip st st' → st' = st
  | ⟨fuel + 1, h⟩ => by simp_all [Flat.exec, Flat.execSimple]

theorem Reaches.seqs_cons {ss : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Reaches ctx (seqs ss) mid st') : Reaches ctx (seqs (s :: ss)) st st' := by
  cases ss <;> first | exact first.seq rest | (rw [rest.skip_inv]; exact first)

theorem Reaches.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Reaches ctx (seqs ys) mid st') : Reaches ctx (seqs (xs ++ ys)) st st' := by
  induction xs generalizing st with
  | nil => rwa [(first : Reaches ctx .skip st mid).skip_inv] at second
  | cons x xs ih =>
    match xs, first with
    | [], first => exact first.seqs_cons second
    | y :: ys', ⟨fuel + 1, h⟩ =>
      simp only [seqs, Flat.exec] at h
      split at h
      · exact Reaches.seqs_cons ⟨fuel, ‹_›⟩ (ih ⟨fuel, h⟩)
      · next other => exact absurd h (other _)

/-- Running the code of each element of a list in turn ends with a property of the whole list
when the code of each element extends it from the elements before. -/
theorem Reaches.flatMap {α : Type} (f : α → List Flat.Stmt) (all : List α)
    (P : List α → Flat.State w → Prop) (step : ∀ done x rest st, done ++ x :: rest = all → P done st
    → ∃ st', Reaches ctx (seqs (f x)) st st' ∧ P (done ++ [x]) st') (start : P [] st) : ∃ st',
    Reaches ctx (seqs (all.flatMap f)) st st' ∧ P all st' := by
  suffices ∀ rest done st, done ++ rest = all → P done st →
      ∃ st', Reaches ctx (seqs (rest.flatMap f)) st st' ∧ P all st' from this all [] st rfl start
  intro rest
  induction rest with
  | nil => exact fun done st split h => ⟨st, .skip st, by simpa [← split] using h⟩
  | cons x rest ih =>
    intro done st split h
    obtain ⟨mid, run, hmid⟩ := step done x rest st split h
    obtain ⟨st', runRest, hst'⟩ := ih (done ++ [x]) mid (by simp [← split]) hmid
    exact ⟨st', by rw [List.flatMap_cons]; exact run.seqs_append runRest, hst'⟩

theorem Reaches.tick (st : Flat.State w) (n : Nat) :
    Reaches ctx (.tick n) st { st with cost := st.cost + n } := ⟨1, rfl⟩

theorem Reaches.mov (st : Flat.State w) (dst : Nat) (src : Flat.Operand) : Reaches ctx
    (.mov dst src) st { st with frame := st.frame.set dst (src.eval st.frame) } :=
  ⟨1, rfl⟩

theorem Reaches.bin (st : Flat.State w) (dst : Nat) (op : Flat.BinOp) (lhs rhs : Flat.Operand) :
    Reaches ctx (.bin dst op lhs rhs) st
    { st with frame := st.frame.set dst (op.eval (lhs.eval st.frame) (rhs.eval st.frame)) } :=
  ⟨1, rfl⟩

theorem Reaches.frameAddr (st : Flat.State w) (dst offset : Nat) : Reaches ctx
    (.frameAddr dst offset) st
    { st with frame := st.frame.set dst (BitVec.ofNat w (st.frame.dataAddr + offset)) } :=
  ⟨1, rfl⟩

theorem Reaches.load {dst : Nat} {width : Flat.Width} {base : Flat.Operand} {offset addr : Nat}
    (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (readable : st.mem.readable addr width.bytes = true) : Reaches ctx (.load dst width base offset)
    st { st with frame := st.frame.set dst (BitVec.ofNat w (st.mem.readNat addr width.bytes)) } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, loadWord, at_, readable]⟩

theorem Reaches.store {width : Flat.Width} {base : Flat.Operand} {offset addr : Nat}
    {src : Flat.Operand} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (writable : st.mem.writable addr width.bytes = true) : Reaches ctx
    (.store width base offset src) st
    { st with mem := st.mem.writeNat addr width.bytes (src.eval st.frame).toNat } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, storeWord, at_, writable]⟩

/-! ## Pieces of a run of bytes -/

/-- The pieces `ps` cover the bytes from offset `start` to offset `stop` in order, each piece
starting where the one before it ends. -/
def Tiles : List (Nat × Flat.Width) → Nat → Nat → Prop
  | [], start, stop => start = stop
  | (o, width) :: ps, start, stop => o = start ∧ Tiles ps (start + width.bytes) stop

theorem Tiles.append : ∀ {xs ys : List (Nat × Flat.Width)} {a b c : Nat}, Tiles xs a b → Tiles ys b
    c → Tiles (xs ++ ys) a c
  | [], _, _, _, _, h₁, h₂ => by simp only [Tiles] at h₁; subst h₁; exact h₂
  | (o, width) :: xs, _, _, _, _, ⟨ho, h₁⟩, h₂ => ⟨ho, Tiles.append h₁ h₂⟩

theorem Tiles.words : ∀ n : Nat, Tiles ((List.range n).map fun i => (8 * i, Flat.Width.w8)) 0
    (8 * n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    exact Tiles.append (Tiles.words n) ⟨rfl, by simp [Flat.Width.bytes, Tiles]; omega⟩

/-- The pieces of a run of `size` bytes cover it in order. -/
theorem pieces_tiles (size : Nat) : Tiles (pieces size) 0 size := by
  unfold pieces
  dsimp only
  refine Tiles.append (b := 8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0) +
      (if 2 ≤ size % 8 % 4 then 2 else 0))
    (Tiles.append (b := 8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0))
      (Tiles.append (Tiles.words _) ?_) ?_) ?_
  all_goals (repeat' split) <;> simp [Tiles, Flat.Width.bytes] <;> omega

/-- A list of pieces that covers a run splits at each piece: the pieces before it cover up to its
start. -/
theorem Tiles.split : ∀ {done : List (Nat × Flat.Width)} {p : Nat × Flat.Width}
    {rest : List (Nat × Flat.Width)} {start stop : Nat}, Tiles (done ++ p :: rest) start stop →
    Tiles done start p.1 ∧ Tiles rest (p.1 + p.2.bytes) stop
  | [], (o, width), rest, start, stop, ⟨ho, h⟩ => by subst ho; exact ⟨rfl, h⟩
  | (o, width) :: done, p, rest, start, stop, ⟨ho, h⟩ =>
    let ⟨a, b⟩ := Tiles.split (done := done) h
    ⟨⟨ho, a⟩, b⟩

/-! ## Bytes and numbers -/

theorem readBytes_length (mem : Memory) (addr count : Nat) :
    (mem.readBytes addr count).length = count := by simp [Memory.readBytes]

theorem readBytes_add (mem : Memory) (addr m n : Nat) : mem.readBytes addr (m + n) = mem.readBytes
    addr m ++ mem.readBytes (addr + m) n := by
  simp [Memory.readBytes, List.range_add, Nat.add_assoc]

theorem bytesToNat_append (xs ys : List UInt8) : Layout.bytesToNat (xs ++ ys) = Layout.bytesToNat xs
    + 256 ^ xs.length * Layout.bytesToNat ys := by
  induction xs <;> simp_all [Layout.bytesToNat]; grind

theorem bytesToNat_lt (xs : List UInt8) : Layout.bytesToNat xs < 256 ^ xs.length := by
  induction xs <;> simp_all [Layout.bytesToNat, Nat.pow_succ]; grind [UInt8.toNat_lt_size]

/-- Or-ing a number shifted above another below `2 ^ shift` adds them. -/
theorem ofNat_or_shiftLeft {low high shift : Nat} (lowLt : low < 2 ^ shift)
    (fits : low + high * 2 ^ shift < 2 ^ 64) : BitVec.ofNat 64 low ||| BitVec.ofNat 64 high <<<
    shift = BitVec.ofNat 64 (low + high * 2 ^ shift) := by
  apply BitVec.eq_of_toNat_eq
  have highFits : high * 2 ^ shift < 2 ^ 64 := by omega
  have highLt : high < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right high (Nat.two_pow_pos shift)) highFits
  have lowLt64 : low < 2 ^ 64 := by omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lowLt64,
    Nat.mod_eq_of_lt highLt, Nat.shiftLeft_eq, Nat.mod_eq_of_lt highFits, Nat.mod_eq_of_lt fits]
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lowLt, Nat.shiftLeft_eq]
  omega

/-- The number of bytes a list of pieces covers. -/
def covered (ps : List (Nat × Flat.Width)) : Nat := (ps.map (·.2.bytes)).sum

theorem Tiles.stop : ∀ {ps : List (Nat × Flat.Width)} {start stop : Nat}, Tiles ps start stop → stop
    = start + covered ps
  | [], _, _, h => by simp only [Tiles] at h; simp [covered, h]
  | (o, width) :: ps, start, stop, ⟨_, h⟩ => by
    rw [Tiles.stop h]; simp [covered]; omega

/-- The pieces of a run of `size` bytes cover `size` bytes. -/
theorem covered_pieces (size : Nat) : covered (pieces size) = size := by
  simpa using (Tiles.stop (pieces_tiles size)).symm

/-- A piece of the pieces of a run of `size` bytes starts where the pieces before it end, and
ends inside the run. -/
theorem pieces_at {size : Nat} {done rest : List (Nat × Flat.Width)} {x : Nat × Flat.Width}
    (split : done ++ x :: rest = pieces size) : x.1 = covered done ∧ x.1 + x.2.bytes ≤ size ∧
    covered (done ++ [x]) = x.1 + x.2.bytes := by
  have ⟨before, after⟩ := Tiles.split (split ▸ pieces_tiles size)
  have := Tiles.stop before; have := Tiles.stop after
  simp only [covered, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil] at *
  omega

theorem Width.bytes_pos (width : Flat.Width) : 0 < width.bytes := by cases width <;> decide

theorem readable_within {mem : Memory} {addr count : Nat} (h : mem.readable addr count = true)
    {start len : Nat} (inside : start + len ≤ count) : mem.readable (addr + start) len = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

theorem writable_within {mem : Memory} {addr count : Nat} (h : mem.writable addr count = true)
    {start len : Nat} (inside : start + len ≤ count) : mem.writable (addr + start) len = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

/-- The address `offset` bytes past a word that holds `base` is `base + offset` when that does not
wrap. -/
theorem effectiveAddr_ofNat {w base offset : Nat} (fits : base + offset < 2 ^ w) {word : Word w}
    (h : word.toNat = base) : effectiveAddr word offset = base + offset := by
  simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt fits]

@[simp] theorem Frame.set_slots {w : Nat} (frame : Flat.Frame w) (n m : Nat) (v : Word w) :
    (frame.set n v).slots m = if m = n then v else frame.slots m := rfl

@[simp] theorem Frame.set_dataAddr {w : Nat} (frame : Flat.Frame w) (n : Nat) (v : Word w) :
    (frame.set n v).dataAddr = frame.dataAddr := rfl


/-! ## Reading a number -/

/-- What `bytesToWord` needs of the state it runs from. This is proof-only evidence. -/
structure WordReadOk {w : Nat} (alloc : Alloc) (st : Flat.State w)
    (size src offset dst : Nat) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the address slot was allocated before -/
  srcBelow : src < alloc.nextSlot
  /-- the target slot was allocated before -/
  dstBelow : dst < alloc.nextSlot
  /-- they differ -/
  apart : dst ≠ src
  /-- at most a word is read -/
  small : size ≤ 8
  /-- the run ends at most at `2 ^ 64` -/
  fits : (st.frame.slots src).toNat + offset + size ≤ 2 ^ 64
  /-- the run is readable -/
  readable : st.mem.readable ((st.frame.slots src).toNat + offset) size = true

/-- Or-ing the number of the next bytes of a run, shifted above the number of the first `o`
bytes, gives the number of both, when they fit in a word. -/
theorem orPiece (mem : Memory) (base o count : Nat) (fits : o + count ≤ 8) : BitVec.ofNat 64
    (Layout.bytesToNat (mem.readBytes base o)) ||| BitVec.ofNat 64
    (Layout.bytesToNat (mem.readBytes (base + o) count)) <<< (8 * o) = BitVec.ofNat 64
    (Layout.bytesToNat (mem.readBytes base (o + count))) := by
  have pow : ∀ n, (256 : Nat) ^ n = 2 ^ (8 * n) := fun n => by rw [Nat.pow_mul]
  have lowLt := bytesToNat_lt (mem.readBytes base o)
  have allLt := bytesToNat_lt (mem.readBytes base (o + count))
  simp only [readBytes_length, pow] at lowLt allLt
  have allFits : 2 ^ (8 * (o + count)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have sum : Layout.bytesToNat (mem.readBytes base o) +
      Layout.bytesToNat (mem.readBytes (base + o) count) * 2 ^ (8 * o) =
      Layout.bytesToNat (mem.readBytes base (o + count)) := by
    rw [readBytes_add, bytesToNat_append, readBytes_length, pow, Nat.mul_comm]
  rw [ofNat_or_shiftLeft lowLt (by omega), sum]

/-- `bytesToWord` leaves the little-endian number of the bytes it reads in its target slot and
changes no other slot allocated before it: each piece's bytes are or-ed in above the rest. -/
theorem bytesToWord_reaches {alloc after : Alloc} {size src offset dst : Nat} {code : Flat.Stmt}
    (lowered : bytesToWord size src offset dst alloc = .ok (code, after))
    {st : Flat.State w} (ok : WordReadOk alloc st size src offset dst) :
    ∃ st', Reaches ctx code st st' ∧
      OnlyFresh alloc { st with frame := st.frame.set dst (BitVec.ofNat w
        (Layout.bytesToNat (st.mem.readBytes ((st.frame.slots src).toNat + offset) size))) }
      st' := by
  obtain ⟨bits, srcLt, dstLt, apart, small, fits, readable⟩ := ok
  subst bits
  simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
  generalize hbase : (st.frame.slots src).toNat + offset = base at fits readable ⊢
  -- after the pieces that cover `c` bytes, the target holds the number of those bytes
  let numberOf : List (Nat × Flat.Width) → Word 64 := fun done =>
    BitVec.ofNat 64 (Layout.bytesToNat (st.mem.readBytes base (covered done)))
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' =>
    OnlyFresh alloc { st with frame := st.frame.set dst (numberOf done) } st'
  have step : ∀ done x rest mid, done ++ x :: rest = pieces size → P done mid →
      ∃ st', Reaches ctx (seqs [.load alloc.nextSlot x.2 (.slot src) (offset + x.1),
          .bin alloc.nextSlot .shl (.slot alloc.nextSlot) (.imm (8 * x.1)),
          .bin dst .bor (.slot dst) (.slot alloc.nextSlot)]) mid st' ∧ P (done ++ [x]) st' := by
    rintro done ⟨o, width⟩ rest mid split fresh
    obtain ⟨at_, inside, grown⟩ := pieces_at split
    dsimp only at at_ inside grown ⊢
    have widthPos := Width.bytes_pos width
    have tNe : dst ≠ alloc.nextSlot := Nat.ne_of_lt dstLt
    have target : mid.frame.slots dst = numberOf done := by simpa using fresh.slots dst dstLt
    have srcSame : mid.frame.slots src = st.frame.slots src := by
      simpa [Ne.symm apart] using fresh.slots src srcLt
    have addr : effectiveAddr ((Flat.Operand.slot src).eval mid.frame) (offset + o) = base + o := by
      rw [← hbase, Nat.add_assoc]
      exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, srcSame])
    have loaded := Reaches.load (ctx := ctx) (st := mid) (dst := alloc.nextSlot)
      (width := width) addr (by rw [fresh.mem]; exact readable_within readable (by omega))
    refine ⟨_, Reaches.seqs_cons loaded (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
      (Reaches.bin _ _ _ _ _)), ⟨fun n lt => ?_, fresh.dataAddr, fresh.mem, fresh.world,
        fresh.cost⟩⟩
    -- the new piece's bytes, shifted above the bytes so far, are or-ed into the target
    have shiftMod : (BitVec.ofNat 64 (8 * o)).toNat % 64 = 8 * o := by
      simp only [BitVec.toNat_ofNat]; omega
    have value : Flat.BinOp.eval .bor (numberOf done) (Flat.BinOp.eval .shl
        (BitVec.ofNat 64 (mid.mem.readNat (base + o) width.bytes)) (BitVec.ofNat 64 (8 * o))) =
        numberOf (done ++ [(o, width)]) := by
      simp only [numberOf, Flat.BinOp.eval, shiftMod, fresh.mem, readNat_eq_bytesToNat, grown,
        ← at_]
      exact orPiece st.mem base o width.bytes (by omega)
    have below := fresh.slots n lt
    simp only [Frame.set_slots, Nat.ne_of_lt lt, ite_false, Flat.Operand.eval, ite_true,
      tNe] at below ⊢
    split <;> simp_all
  obtain ⟨st', run, done⟩ := Reaches.flatMap (ctx := ctx) _ (pieces size) P step
    (st := { st with frame := st.frame.set dst (BitVec.ofNat 64 0) })
    (by simpa [P, numberOf, covered, Memory.readBytes, Layout.bytesToNat] using OnlyFresh.refl _ _)
  refine ⟨st', Reaches.seqs_cons (Reaches.mov st dst (.imm 0)) run, ?_⟩
  simpa [P, numberOf, covered_pieces] using done

/-! ## Values in memory -/

/-- Chunks that each take `size` bytes, made by a step that may fail, take `size` bytes per
element together. -/
theorem mapM_flatten_length {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) : ∀ (xs : List α)
    (chunks : List (List UInt8)), xs.mapM f = some chunks → chunks.flatten.length = xs.length * size
  | [], chunks, h => by simp_all
  | x :: xs, chunks, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨chunk, hx, rest, hrest, rfl⟩ := h
    simp [each x chunk hx, mapM_flatten_length each xs rest hrest, Nat.add_mul, Nat.add_comm]

mutual
/-- A value's bytes with its references as addresses take its type's size. -/
theorem Ty.encodeIn_length (width : Width) (homeOf : Path → Option PathHome) : (ty : Ty) → ∀ v
    bytes, Ty.encodeIn width homeOf ty v = some bytes → bytes.length = ty.size width
  | .unit, v, bytes, h => by cases v <;> simp [Ty.encodeIn] at h; subst h; rfl
  | .scalar s, v, bytes, h => (Layout.roundTrip width (.scalar s) v bytes h).1
  | .arr elem len, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    next same =>
    obtain ⟨chunks, hchunks, rfl⟩ := h
    rw [mapM_flatten_length (Ty.encodeIn_length width homeOf elem) _ chunks hchunks, same]; rfl
  | .struct fields _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have ends := TyList.encodeFieldsIn_length width homeOf fields _ 0 inner hinner
    have round := Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
      (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [List.length_append, Layout.zeros_length, Ty.size, Ty.shape, Layout.structShape]
      at ends ⊢
    omega
  | .enum payloads _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨payload, hpayload, rfl⟩ := h
    exact (Layout.enumBytes_spec width _ ‹_›
      (TyList.encodeAtIn_length width homeOf payloads _ _ payload hpayload)).size
  | .ref _ _, v, bytes, h => by
    cases v <;> simp [Ty.encodeIn] at h; obtain ⟨_, _, rfl⟩ := h; simp [Ty.size, Ty.shape]
  | .slice _ _, _, _, h => by simp [Ty.encodeIn] at h
  | .slots elem len, v, bytes, h => (Layout.roundTrip width (.slots elem len) v bytes h).1
/-- A structure's fields from `offset`, with references as addresses, end where the last field
ends. -/
theorem TyList.encodeFieldsIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (fields : TyList) → ∀ vs offset bytes, TyList.encodeFieldsIn width homeOf fields vs offset =
    some bytes → offset + bytes.length = Layout.fieldsEnd (fields.shapes width) offset
  | .nil, vs, offset, bytes, h => by
    cases vs <;> simp_all [TyList.encodeFieldsIn, Layout.fieldsEnd, TyList.shapes]
  | .cons t ts, [], _, _, h => by simp [TyList.encodeFieldsIn] at h
  | .cons t ts, v :: rest, offset, bytes, h => by
    simp only [TyList.encodeFieldsIn] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next here later hhere hlater =>
    subst h
    have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
    have hlen := Ty.encodeIn_length width homeOf t v here hhere
    have llen := TyList.encodeFieldsIn_length width homeOf ts rest _ later hlater
    simp only [Ty.size, Ty.align] at *; simp [TyList.shapes, Layout.fieldsEnd]; omega
/-- The payload of constructor `tag`, with references as addresses, fits in the largest
payload. -/
theorem TyList.encodeAtIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (payloads : TyList) → ∀ tag v bytes, TyList.encodeAtIn width homeOf payloads tag v = some bytes
    → bytes.length ≤ Layout.maxSize (payloads.shapes width)
  | .nil, _, _, _, h => by simp [TyList.encodeAtIn] at h
  | .cons t ts, 0, v, bytes, h => Ty.encodeIn_length width homeOf t v bytes h ▸ Nat.le_max_left _ _
  | .cons t ts, k + 1, v, bytes, h => by
    have := TyList.encodeAtIn_length width homeOf ts k v bytes h
    simp only [TyList.shapes, Layout.maxSize]; omega
end

mutual
/-- A value of a type that holds no reference has the same bytes in memory as its encoding. -/
theorem Ty.encodeIn_eq (width : Width) (homeOf : Path → Option PathHome) : (ty : Ty) → Ty.holdsRef
    ty = false → ∀ v, Ty.encodeIn width homeOf ty v = ty.encode width v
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
theorem TyList.encodeFieldsIn_eq (width : Width) (homeOf : Path → Option PathHome) :
    (fields : TyList) → Ty.holdsRef.TyList.holdsRef fields = false → ∀ vs offset,
    TyList.encodeFieldsIn width homeOf fields vs offset = fields.encodeFields width vs offset
  | .nil, _, vs, _ => by cases vs <;> rfl
  | .cons t ts, h, vs, offset => by
    simp only [Ty.holdsRef.TyList.holdsRef, Bool.or_eq_false_iff] at h
    cases vs with
    | nil => rfl
    | cons v rest =>
      simp only [TyList.encodeFieldsIn, TyList.encodeFields, Ty.encodeIn_eq width homeOf t h.1,
        TyList.encodeFieldsIn_eq width homeOf ts h.2]
      cases Ty.encode width t v <;> cases TyList.encodeFields width ts rest _ <;> rfl
/-- An enum's payloads hold no reference, so their bytes in memory are their encoding. -/
theorem TyList.encodeAtIn_eq (width : Width) (homeOf : Path → Option PathHome) : (payloads : TyList)
    → Ty.holdsRef.TyList.holdsRef payloads = false → ∀ tag v, TyList.encodeAtIn width homeOf
    payloads tag v = payloads.encodeAt width tag v
  | .nil, _, _, _ => rfl
  | .cons t ts, h, tag, v => by
    simp only [Ty.holdsRef.TyList.holdsRef, Bool.or_eq_false_iff] at h
    cases tag with
    | zero => exact Ty.encodeIn_eq width homeOf t h.1 v
    | succ k => exact TyList.encodeAtIn_eq width homeOf ts h.2 k v
end

/-! ## Runs that end -/

/-- Some run of the Flat statement `code` from `st` ends with `out`, which is not running out of
fuel. -/
def Ends {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st : Flat.State w)
    (out : Flat.Outcome w) : Prop :=
  out ≠ .outOfFuel ∧ ∃ fuel, Flat.exec ctx fuel code st = out

theorem Reaches.ends {code : Flat.Stmt} {st st' : Flat.State w} (h : Reaches ctx code st st') :
    Ends ctx code st (.normal st') := ⟨by simp, h⟩

theorem Ends.seq_normal (first : Reaches ctx a st mid) (second : Ends ctx b mid out) : Ends ctx
    (.seq a b) st out :=
  let ⟨_, e₁⟩ := first; let ⟨fueled, _, e₂⟩ := second; ⟨fueled, _, exec_seq_normal e₁ e₂ fueled⟩

theorem Ends.seqs_cons {s y : Flat.Stmt} {ys : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Ends ctx (seqs (y :: ys)) mid out) : Ends ctx (seqs (s :: y :: ys)) st out :=
  Ends.seq_normal first rest

theorem Ends.seqs_stop {ys : List Flat.Stmt} (first : Ends ctx s st out)
    (stops : ∀ mid, out ≠ .normal mid) : Ends ctx (seqs (s :: ys)) st out := by
  cases ys; · exact first
  let ⟨fueled, _, e⟩ := first; exact ⟨fueled, _, exec_seq_stop e stops⟩

theorem Ends.br (st : Flat.State w) (depth : Nat) : Ends ctx (.br depth) st (.branch depth st) :=
  ⟨by simp, 1, rfl⟩

theorem Ends.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Ends ctx b st out) : Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h; ⟨fueled, fuel + 1, by simpa only [Flat.exec, zero, ↓reduceIte]⟩

theorem Reaches.ite_true {cond : Flat.Operand} (nonzero : cond.eval st.frame ≠ 0)
    (h : Reaches ctx a st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h; ⟨fuel + 1, by simp only [Flat.exec, nonzero, ↓reduceIte]; exact e⟩

/-- How a `block` ends when its body ends with `out`. -/
def blockExit : Flat.Outcome w → Flat.Outcome w
  | .branch 0 st => .normal st
  | .branch (d + 1) st => .branch d st
  | out => out

/-- How a `loop` ends when its body ends with `out`, which is not `br 0`. -/
def loopExit : Flat.Outcome w → Flat.Outcome w
  | .branch (d + 1) st => .branch d st
  | out => out

theorem Ends.block {body : Flat.Stmt} (h : Ends ctx body st out) : Ends ctx (.block body) st
    (blockExit out) := by
  obtain ⟨fueled, fuel, e⟩ := h
  refine ⟨?_, fuel + 1, ?_⟩ <;> rcases out with _ | ⟨_ | _, _⟩ <;> simp_all [blockExit, Flat.exec]

/-- A loop whose body ends other than by `br 0` ends as `loopExit` says. -/
theorem Ends.loop_exit {body : Flat.Stmt} (ends : Ends ctx body st out)
    (notNext : ∀ st', out ≠ .branch 0 st') : Ends ctx (.loop body) st (loopExit out) := by
  obtain ⟨fueled, fuel, e⟩ := ends
  refine ⟨?_, fuel + 1, ?_⟩ <;> rcases out with _ | ⟨_ | _, _⟩ <;> simp_all [loopExit, Flat.exec]

/-- A `loop` whose body either runs an iteration by `br 0` from `inv i` to `inv (i + 1)` while
`i < count`, or ends some other way that `done` accepts, ends that way. -/
theorem Ends.loop {body : Flat.Stmt} (inv : Nat → Flat.State w → Prop)
    (done : Flat.Outcome w → Prop) (count : Nat) (step : ∀ i st, i ≤ count → inv i st → (i < count ∧
    ∃ st', Ends ctx body st (.branch 0 st') ∧ inv (i + 1) st') ∨ ∃ out, Ends ctx body st out ∧ (∀
    st', out ≠ .branch 0 st') ∧ done out) : ∀ i st, i ≤ count → inv i st → ∃ out, Ends ctx
    (.loop body) st (loopExit out) ∧ done out := by
  intro i
  induction h : count - i generalizing i with
  | zero | succ k ih =>
    intro st le holds
    rcases step i st le holds with ⟨lt, st', ⟨-, fuel, e⟩, next⟩ | ⟨out, ends, notNext, ok⟩
    · first
      | omega
      | obtain ⟨out, ⟨fueled, fuel', e'⟩, ok⟩ := ih (i + 1) (by omega) st' (by omega) next
        refine ⟨out, ⟨fueled, max fuel fuel' + 1, ?_⟩, ok⟩
        simp only [Flat.exec, exec_more e (by simp) (Nat.le_max_left _ _)]
        exact exec_more e' fueled (Nat.le_max_right _ _)
    · exact ⟨out, Ends.loop_exit ends notNext, ok⟩

/-! ## Copying bytes -/

theorem writeBytes_nil (mem : Memory) (addr : Nat) : mem.writeBytes addr [] = mem := by
  cases mem; simp only [Memory.writeBytes, List.length_nil]; congr; funext a; simp; omega

theorem writeBytes_append (mem : Memory) (addr : Nat) (xs ys : List UInt8) :
    (mem.writeBytes addr xs).writeBytes (addr + xs.length) ys = mem.writeBytes addr (xs ++ ys) := by
  cases mem
  simp only [Memory.writeBytes, List.length_append, Memory.mk.injEq, and_true]
  funext a
  grind

theorem readBytes_writeBytes_apart (mem : Memory) {addr count at_ : Nat} (data : List UInt8)
    (apart : addr + count ≤ at_ ∨ at_ + data.length ≤ addr) : (mem.writeBytes at_ data).readBytes
    addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, Memory.writeBytes]
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  simp only [show ¬(at_ ≤ addr + i ∧ addr + i < at_ + data.length) from by omega, ↓reduceIte]


@[simp] theorem readable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).readable addr count = mem.readable addr count :=
  rfl

@[simp] theorem writable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).writable addr count = mem.writable addr count :=
  rfl

theorem natBytes_bytesToNat : ∀ bytes : List UInt8, Memory.natBytes (Layout.bytesToNat bytes)
    bytes.length = bytes
  | [] => rfl
  | b :: bs => by
    have : b.toNat < 256 := b.toNat_lt_size
    rw [List.length_cons, Memory.natBytes_succ, Layout.bytesToNat,
      show (b.toNat + 256 * Layout.bytesToNat bs) / 256 = Layout.bytesToNat bs by omega,
      natBytes_bytesToNat bs]
    congr 1; apply UInt8.toNat_inj.1; simp only [UInt8.toNat_ofNat']; omega

/-- A copy of `size` bytes from `src` to `dst` in the memory `mem` before it. This is data. -/
structure ByteCopy where
  /-- the first byte copied -/
  src : Nat
  /-- where the first byte goes -/
  dst : Nat
  /-- the number of bytes -/
  size : Nat
  /-- the memory before the copy -/
  mem : Memory

/-- What a copy needs: both runs end below `2 ^ 64`, the source is readable, the destination is
writable, and they share no byte or are the same run. This is proof-only evidence. -/
structure ByteCopy.Ok (copy : ByteCopy) : Prop where
  /-- the source ends below `2 ^ 64` -/
  srcFits : copy.src + copy.size ≤ 2 ^ 64
  /-- the destination ends below `2 ^ 64` -/
  dstFits : copy.dst + copy.size ≤ 2 ^ 64
  /-- the source is readable -/
  readable : copy.mem.readable copy.src copy.size = true
  /-- the destination is writable -/
  writable : copy.mem.writable copy.dst copy.size = true
  /-- the runs share no byte, or are the same run, which a copy leaves as it was -/
  apart : copy.src + copy.size ≤ copy.dst ∨ copy.dst + copy.size ≤ copy.src ∨ copy.src = copy.dst

/-- The memory once the first `count` bytes are copied. -/
def ByteCopy.after (copy : ByteCopy) (count : Nat) : Memory :=
  copy.mem.writeBytes copy.dst (copy.mem.readBytes copy.src count)

theorem ByteCopy.after_zero (copy : ByteCopy) : copy.after 0 = copy.mem := by
  simp [ByteCopy.after, Memory.readBytes, writeBytes_nil]

/-- The frame `frame'` differs from `frame` at most in the slots `temps`. -/
def SameBut (temps : List Nat) (frame frame' : Flat.Frame w) : Prop :=
  frame'.dataAddr = frame.dataAddr ∧ ∀ n, n ∉ temps → frame'.slots n = frame.slots n

theorem SameBut.refl (temps : List Nat) (frame : Flat.Frame w) : SameBut temps frame frame :=
  ⟨rfl, fun _ _ => rfl⟩

theorem SameBut.set {temps : List Nat} {frame frame' : Flat.Frame w}
    (h : SameBut temps frame frame') {n : Nat} (mem : n ∈ temps) (v : Word w) : SameBut temps frame
    (frame'.set n v) :=
  ⟨h.1, fun m out => by
    have : m ≠ n := fun eq => out (eq ▸ mem)
    simp only [Frame.set_slots, this, ite_false]; exact h.2 m out⟩

/-- The pieces of `count` bytes from offset `start` of a copy, read and written through address
slots plus offsets by way of slot `temp`. This is data. -/
structure PiecesRun where
  /-- the slot the bytes pass through -/
  temp : Nat
  /-- the slot of the source address -/
  srcBase : Nat
  /-- the offset from it -/
  srcOffset : Nat
  /-- the slot of the destination address -/
  dstBase : Nat
  /-- the offset from it -/
  dstOffset : Nat
  /-- where the pieces start in the run -/
  start : Nat
  /-- the number of bytes they cover -/
  count : Nat

/-- The code of a run of pieces, as `copyBytes` writes it. -/
def PiecesRun.code (r : PiecesRun) : List Flat.Stmt :=
  (pieces r.count).flatMap fun x =>
    [.load r.temp x.2 (.slot r.srcBase) (r.srcOffset + x.1),
     .store x.2 (.slot r.dstBase) (r.dstOffset + x.1) (.slot r.temp)]

/-- What a run of pieces needs of the state it runs from: the bytes before it are copied and its
address slots hold the run's addresses at its start. This is proof-only evidence. -/
structure PiecesRun.Ready {w : Nat} (copy : ByteCopy) (r : PiecesRun) (st : Flat.State w) :
    Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the copy is one that can be made -/
  ok : copy.Ok
  /-- the pieces lie inside the run -/
  inside : r.start + r.count ≤ copy.size
  /-- the bytes before them are copied -/
  mem : st.mem = copy.after r.start
  /-- the source address -/
  srcAt : (st.frame.slots r.srcBase).toNat + r.srcOffset = copy.src + r.start
  /-- the destination address -/
  dstAt : (st.frame.slots r.dstBase).toNat + r.dstOffset = copy.dst + r.start
  /-- the source's address slot is not the temporary -/
  srcApart : r.srcBase ≠ r.temp
  /-- the destination's address slot is not the temporary -/
  dstApart : r.dstBase ≠ r.temp

/-- A run of pieces copies its bytes and changes only its temporary slot. Each piece loads the
next bytes of the source, which the copy has not written, and stores them at the destination. -/
theorem PiecesRun.reaches {copy : ByteCopy} {r : PiecesRun} {st : Flat.State w}
    (ready : r.Ready copy st) :
    ∃ frame', Reaches ctx (seqs r.code) st
      { st with frame := frame', mem := copy.after (r.start + r.count) } ∧
      SameBut [r.temp] st.frame frame' := by
  obtain ⟨bits, ok, inside, mem, srcAt, dstAt, srcApart, dstApart⟩ := ready
  subst bits
  obtain ⟨srcFits, dstFits, readable, writable, apart⟩ := ok
  -- after the pieces that cover `c` bytes, the first `start + c` bytes are copied
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' =>
    st'.mem = copy.after (r.start + covered done) ∧ st'.world = st.world ∧ st'.cost = st.cost ∧
      SameBut [r.temp] st.frame st'.frame
  have step : ∀ done x rest mid, done ++ x :: rest = pieces r.count → P done mid →
      ∃ st', Reaches ctx (seqs [.load r.temp x.2 (.slot r.srcBase) (r.srcOffset + x.1),
        .store x.2 (.slot r.dstBase) (r.dstOffset + x.1) (.slot r.temp)]) mid st' ∧
        P (done ++ [x]) st' := by
    rintro done ⟨o, width⟩ rest mid split ⟨midMem, world, cost, same⟩
    obtain ⟨at_, within, grown⟩ := pieces_at split
    dsimp only at at_ within grown ⊢
    rw [← at_] at midMem
    have widthPos := Width.bytes_pos width
    have widthSmall : width.bytes ≤ 8 := by cases width <;> decide
    have srcSame : mid.frame.slots r.srcBase = st.frame.slots r.srcBase :=
      same.2 _ (by simp [srcApart])
    have dstSame : mid.frame.slots r.dstBase = st.frame.slots r.dstBase :=
      same.2 _ (by simp [dstApart])
    -- the source bytes are not among those the copy has written
    have bytesLen := readBytes_length copy.mem (copy.src + (r.start + o)) width.bytes
    have readSame : mid.mem.readBytes (copy.src + (r.start + o)) width.bytes =
        copy.mem.readBytes (copy.src + (r.start + o)) width.bytes := by
      rw [midMem, ByteCopy.after, readBytes_writeBytes_apart _ _ (by
        rw [readBytes_length]; rcases apart with h | h | h <;> omega)]
    have loaded := Reaches.load (ctx := ctx) (st := mid) (dst := r.temp) (width := width)
      (base := .slot r.srcBase) (offset := r.srcOffset + o) (addr := copy.src + (r.start + o))
      (by rw [Flat.Operand.eval, srcSame]
          exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by rw [midMem]; simpa [ByteCopy.after, Nat.add_assoc] using
            readable_within readable (show r.start + o + width.bytes ≤ copy.size by omega))
    -- the stored word is the source's bytes
    have small := bytesToNat_lt (copy.mem.readBytes (copy.src + (r.start + o)) width.bytes)
    have pow : (256 : Nat) ^ width.bytes ≤ 2 ^ 64 := by cases width <;> simp [Flat.Width.bytes]
    let word : Word 64 := BitVec.ofNat 64 (mid.mem.readNat (copy.src + (r.start + o)) width.bytes)
    have stored := Reaches.store (ctx := ctx)
      (st := { mid with frame := mid.frame.set r.temp word })
      (width := width) (base := .slot r.dstBase) (src := .slot r.temp)
      (offset := r.dstOffset + o) (addr := copy.dst + (r.start + o))
      (by simp only [Flat.Operand.eval, Frame.set_slots, dstApart, ite_false, dstSame]
          exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by rw [midMem]; simpa [ByteCopy.after, Nat.add_assoc] using
            writable_within writable (show r.start + o + width.bytes ≤ copy.size by omega))
    refine ⟨_, Reaches.seqs_cons loaded stored, ?_, world, cost, same.set (by simp) word⟩
    simp only [Flat.Operand.eval, Frame.set_slots, ite_true, word, BitVec.toNat_ofNat,
      readNat_eq_bytesToNat, readSame, bytesLen] at small ⊢
    rw [Nat.mod_eq_of_lt (by omega), Memory.writeNat]
    have back := natBytes_bytesToNat (copy.mem.readBytes (copy.src + (r.start + o)) width.bytes)
    rw [bytesLen] at back
    have shift := writeBytes_append copy.mem copy.dst (copy.mem.readBytes copy.src (r.start + o))
      (copy.mem.readBytes (copy.src + (r.start + o)) width.bytes)
    rw [readBytes_length] at shift
    rw [back, midMem, ByteCopy.after, shift, ← readBytes_add, ByteCopy.after, grown,
      Nat.add_assoc]
  obtain ⟨st', run, stMem, world, cost, same⟩ := Reaches.flatMap (ctx := ctx) _ (pieces r.count)
    P step (st := st) ⟨by simp [covered, mem], rfl, rfl, SameBut.refl _ _⟩
  refine ⟨st'.frame, ?_, same⟩
  have : st' = { st with frame := st'.frame, mem := copy.after (r.start + r.count) } := by
    cases st'; simp_all [covered_pieces]
  exact this ▸ run

/-! ## Loops over words -/

theorem SameBut.trans_sub {temps more : List Nat} {f g h : Flat.Frame w} (first : SameBut temps f g)
    (second : SameBut more g h) (sub : ∀ n ∈ more, n ∈ temps) : SameBut temps f h :=
  ⟨second.1.trans first.1, fun n out => (second.2 n fun m => out (sub n m)).trans (first.2 n out)⟩

theorem Ends.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Ends ctx (seqs ys) mid out) (nonempty : ys ≠ []) :
    Ends ctx (seqs (xs ++ ys)) st out := by
  induction xs generalizing st with
  | nil => rwa [(first : Reaches ctx .skip st mid).skip_inv] at second
  | cons x xs ih =>
    match xs, first with
    | [], first =>
      obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil nonempty
      exact Ends.seqs_cons first second
    | y :: ys', ⟨fuel + 1, h⟩ =>
      simp only [seqs, Flat.exec] at h
      split at h
      · exact Ends.seqs_cons ⟨fuel, ‹_›⟩ (ih ⟨fuel, h⟩)
      · next other => exact absurd h (other _)

/-- The code that advances each address slot of a list by 8. -/
def advance (addrs : List Nat) : List Flat.Stmt :=
  addrs.map fun a => .bin a .add (.slot a) (.imm 8)

/-- Advancing distinct address slots adds 8 to each and changes no other slot. -/
theorem Reaches.advance {addrs : List Nat} (nodup : addrs.Nodup) (st : Flat.State w) :
    ∃ frame', Reaches ctx (seqs (advance addrs)) st { st with frame := frame' } ∧
      SameBut addrs st.frame frame' ∧ ∀ a ∈ addrs, frame'.slots a = st.frame.slots a + 8 := by
  induction addrs generalizing st with
  | nil => exact ⟨st.frame, Reaches.skip st, SameBut.refl _ _, by simp⟩
  | cons a rest ih =>
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨frame', run, same, adv⟩ := ih nodup _
    refine ⟨frame', Reaches.seqs_cons (Reaches.bin st a .add (.slot a) (.imm 8)) run,
      ((SameBut.refl (a :: rest) _).set (by simp) _).trans_sub same (by simp_all),
      fun b mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [same.2 b notIn]; simp [Flat.BinOp.eval, Flat.Operand.eval]
    · rw [adv b mem]; simp [show b ≠ a from fun e => notIn (e ▸ mem)]

/-- The loop `wordLoop` writes: its counter and test slots, the address slots it advances by 8
after each word, the code of one word, and the number of words. This is data. -/
structure WordLoop where
  /-- the slot of the iteration counter -/
  counter : Nat
  /-- the slot of the loop's test -/
  test : Nat
  /-- the address slots, advanced by 8 each iteration -/
  addrs : List Nat
  /-- the code of one word -/
  piece : Flat.Stmt
  /-- the number of words -/
  words : Nat

/-- The body of the loop, as `wordLoop` writes it. -/
def WordLoop.body (c : WordLoop) : Flat.Stmt :=
  seqs ([.bin c.test .ult (.slot c.counter) (.imm c.words), .ite (.slot c.test) .skip (.br 1),
    c.piece] ++ advance c.addrs ++ [.bin c.counter .add (.slot c.counter) (.imm 1), .br 0])

/-- The state `st` of a word loop started from `st₀` after `i` iterations, whose pieces leave
memory `memAt i` and change the slots `temps`. This is proof-only evidence. -/
structure WordLoop.At {w : Nat} (c : WordLoop) (temps : List Nat) (memAt : Nat → Memory)
    (st₀ st : Flat.State w) (i : Nat) : Prop where
  /-- the pieces so far have written memory -/
  mem : st.mem = memAt i
  /-- the events are kept -/
  world : st.world = st₀.world
  /-- the cost is kept -/
  cost : st.cost = st₀.cost
  /-- the addresses have advanced -/
  addrs : ∀ a ∈ c.addrs, st.frame.slots a = BitVec.ofNat w ((st₀.frame.slots a).toNat + 8 * i)
  /-- the counter counts the iterations -/
  counter : st.frame.slots c.counter = BitVec.ofNat w i
  /-- no other slot has changed -/
  same : SameBut (c.counter :: c.test :: c.addrs ++ temps) st₀.frame st.frame

/-- What a word loop needs: its slots are distinct, its count fits a word, and each piece takes
the loop from one iteration's memory to the next's, changing only the slots `temps`. This is
proof-only evidence. -/
structure WordLoop.Ready {w : Nat} (ctx : Flat.Ctx w) (c : WordLoop) (temps : List Nat)
    (memAt : Nat → Memory) (st₀ : Flat.State w) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the number of words fits a word -/
  wordsFit : c.words < 2 ^ 64
  /-- the loop's slots are distinct -/
  distinct : (c.counter :: c.test :: c.addrs ++ temps).Nodup
  /-- a piece writes the next word -/
  piece : ∀ i st, i < c.words → c.At temps memAt st₀ st i → ∃ frame',
    Reaches ctx c.piece st { st with frame := frame', mem := memAt (i + 1) } ∧
      SameBut temps st.frame frame'

/-- A word loop runs its pieces: while words are left the body runs one and branches back, and
then it leaves by `br 1`. -/
theorem WordLoop.reaches {c : WordLoop} {temps : List Nat} {memAt : Nat → Memory}
    {st₀ st : Flat.State w} (ready : c.Ready ctx temps memAt st₀)
    (start : c.At temps memAt st₀ st 0) :
    ∃ st', Reaches ctx (.block (.loop c.body)) st st' ∧ c.At temps memAt st₀ st' c.words := by
  obtain ⟨bits, wordsFit, distinct, piece⟩ := ready
  subst bits
  have addrsNodup := ((List.nodup_cons.1 (List.nodup_cons.1 distinct).2).2).sublist
    (List.sublist_append_left c.addrs temps)
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at distinct
  obtain ⟨⟨counterTest, counterAddrs, counterTemps⟩, ⟨testAddrs, testTemps⟩, apart⟩ := distinct
  obtain ⟨out, ends, st', rfl, at_⟩ := Ends.loop (ctx := ctx) (body := c.body)
    (fun i st' => c.At temps memAt st₀ st' i)
    (fun out => ∃ st', out = .branch 1 st' ∧ c.At temps memAt st₀ st' c.words) c.words
    (fun i st le at_ => by
      -- the test compares the counter with the number of words
      let st₁ : Flat.State 64 :=
        { st with frame := st.frame.set c.test (if i < c.words then 1 else 0) }
      have at₁ : c.At temps memAt st₀ st₁ i :=
        { at_ with
          addrs := fun a mem => by
            simp [st₁, show a ≠ c.test from fun e => testAddrs (e ▸ mem), at_.addrs a mem]
          counter := by simp [st₁, counterTest, at_.counter]
          same := at_.same.set (by simp) _ }
      have tested : Reaches ctx (.bin c.test .ult (.slot c.counter) (.imm c.words)) st st₁ := by
        simpa only [Flat.BinOp.eval, Flat.Operand.eval, at_.counter, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt wordsFit] using
          Reaches.bin (ctx := ctx) st c.test .ult (.slot c.counter) (.imm c.words)
      rcases Nat.lt_or_eq_of_le le with left | rfl
      rotate_left
      · -- the test fails and the body leaves by `br 1`
        exact .inr ⟨.branch 1 st₁, Ends.seqs_cons tested (Ends.seqs_stop
          (Ends.ite_false (by simp [st₁, Flat.Operand.eval]) (Ends.br st₁ 1)) (by simp)),
          by simp, st₁, rfl, at₁⟩
      refine .inl ⟨left, ?_⟩
      have passed : Reaches ctx (.ite (.slot c.test) .skip (.br 1)) st₁ st₁ :=
        Reaches.ite_true (by simp [st₁, Flat.Operand.eval, left]) (Reaches.skip st₁)
      -- the piece, then the addresses and the counter advance, and the body branches back
      obtain ⟨frame₂, pieced, same₂⟩ := piece i st₁ left at₁
      obtain ⟨frame₃, advanced, same₃, adv₃⟩ := Reaches.advance (ctx := ctx) addrsNodup
        { st₁ with frame := frame₂, mem := memAt (i + 1) }
      have body : c.body = seqs (([.bin c.test .ult (.slot c.counter) (.imm c.words),
          .ite (.slot c.test) .skip (.br 1), c.piece] ++ advance c.addrs) ++
          [.bin c.counter .add (.slot c.counter) (.imm 1), .br 0]) := by
        simp [WordLoop.body]
      rw [body]
      refine ⟨_, Ends.seqs_append (Reaches.seqs_append (Reaches.seqs_cons tested
        (Reaches.seqs_cons passed pieced)) advanced) (Ends.seqs_cons (Reaches.bin _ _ _ _ _)
          (Ends.br _ 0)) (by simp), ?_⟩
      -- what the slots hold after the iteration
      have kept : ∀ n, n ∉ temps → n ∉ c.addrs → frame₃.slots n = st₁.frame.slots n :=
        fun n t a => (same₃.2 n a).trans (same₂.2 n t)
      refine ⟨rfl, at_.world, at_.cost, fun a mem => ?_, ?_, ?_⟩
      · simp only [Frame.set_slots, show a ≠ c.counter from fun e => counterAddrs (e ▸ mem),
          ite_false, adv₃ a mem]
        rw [same₂.2 a fun t => (List.nodup_append.1 apart).2.2 a mem a t rfl, at₁.addrs a mem,
          show (8 : Word 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add_ofNat, Nat.mul_succ,
          Nat.add_assoc]
      · simp only [Frame.set_slots, ite_true, Flat.BinOp.eval, Flat.Operand.eval,
          kept _ counterTemps counterAddrs, at₁.counter, BitVec.ofNat_add_ofNat]
      · exact ((at₁.same.trans_sub same₂ (by simp_all)).trans_sub same₃ (by simp_all)).set
          (by simp) _)
    0 st (Nat.zero_le _) start
  exact ⟨st', (Ends.block ends : Ends ctx _ st (.normal st')).2, at_⟩

/-! ## `copyBytes` -/

/-- The slots and offsets `copyBytes` copies between: the source address is in slot `src` plus
`srcOffset`, and the destination address in slot `dst` plus `dstOffset`. This is data. -/
structure CopySlots where
  /-- the slot of the source address -/
  src : Nat
  /-- the offset from it -/
  srcOffset : Nat
  /-- the slot of the destination address -/
  dst : Nat
  /-- the offset from it -/
  dstOffset : Nat

/-- What `copyBytes` needs of the state it runs from. This is proof-only evidence. -/
structure CopySlots.Ready {w : Nat} (alloc : Alloc) (st : Flat.State w) (slots : CopySlots)
    (copy : ByteCopy) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the source's slot was allocated before -/
  srcBelow : slots.src < alloc.nextSlot
  /-- the destination's slot was allocated before -/
  dstBelow : slots.dst < alloc.nextSlot
  /-- the copy is one that can be made -/
  ok : copy.Ok
  /-- it is made from the state's memory -/
  mem : st.mem = copy.mem
  /-- the source address -/
  srcAt : (st.frame.slots slots.src).toNat + slots.srcOffset = copy.src
  /-- the destination address -/
  dstAt : (st.frame.slots slots.dst).toNat + slots.dstOffset = copy.dst

/-- `copyBytes` writes the source's bytes over the destination and changes no slot allocated
before it, copying a long run's 8-byte words in a loop first. -/
theorem copyBytes_reaches {alloc after : Alloc} {slots : CopySlots} {copy : ByteCopy}
    {code : Flat.Stmt} (lowered : copyBytes copy.size slots.src slots.srcOffset slots.dst
    slots.dstOffset alloc = .ok (code, after)) (ready : slots.Ready alloc st copy) : ∃ st', Reaches
    ctx code st st' ∧ OnlyFresh alloc { st with mem := copy.after copy.size } st' := by
  obtain ⟨bits, srcBelow, dstBelow, ok, mem, srcAt, dstAt⟩ := ready
  subst bits
  simp only [copyBytes, M.bind_ok, freshSlot_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, lowered⟩ := lowered
  have srcT : slots.src ≠ alloc.nextSlot := Nat.ne_of_lt srcBelow
  have dstT : slots.dst ≠ alloc.nextSlot := Nat.ne_of_lt dstBelow
  split at lowered
  · -- a short run is copied piece by piece
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    obtain ⟨frame', run, same⟩ := PiecesRun.reaches (ctx := ctx) (copy := copy)
      (r := ⟨alloc.nextSlot, slots.src, slots.srcOffset, slots.dst, slots.dstOffset, 0, copy.size⟩)
      (st := st) ⟨rfl, ok, by simp, by simp [mem, ByteCopy.after_zero], by simpa using srcAt,
        by simpa using dstAt, srcT, dstT⟩
    refine ⟨_, run, fun n lt => ?_, same.1, by simp, rfl, rfl⟩
    simpa using same.2 n (by simp; omega)
  · -- a long run is copied a word at a time, and then its last bytes piece by piece
    simp only [M.bind_ok, freshSlot_ok, wordLoop, M.pure_ok] at lowered
    obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _,
      ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ := lowered
    dsimp only
    have := ok.srcFits; have := ok.dstFits
    let N := alloc.nextSlot
    let c : WordLoop := ⟨N + 1 + 1 + 1, N + 1 + 1 + 1 + 1, [N + 1, N + 1 + 1],
      seqs [.load N .w8 (.slot (N + 1)) slots.srcOffset,
        .store .w8 (.slot (N + 1 + 1)) slots.dstOffset (.slot N)], copy.size / 8⟩
    -- the addresses go to the loop's slots, and the counter starts at zero
    let frame₂ : Flat.Frame 64 := (st.frame.set (N + 1) (st.frame.slots slots.src)).set
      (N + 1 + 1) (st.frame.slots slots.dst)
    let st₂ : Flat.State 64 := { st with frame := frame₂ }
    let st₃ : Flat.State 64 := { st₂ with frame := st₂.frame.set (N + 1 + 1 + 1) 0 }
    have moved : Reaches ctx (seqs [.mov (N + 1) (.slot slots.src),
        .mov (N + 1 + 1) (.slot slots.dst)]) st st₂ := by
      have := (Reaches.mov (ctx := ctx) st (N + 1) (.slot slots.src)).seqs_cons
        (ss := [.mov (N + 1 + 1) (.slot slots.dst)]) (Reaches.mov _ _ _)
      simpa [st₂, frame₂, Flat.Operand.eval, show slots.dst ≠ N + 1 by omega] using this
    have s₂ : st₂.frame.slots (N + 1) = st.frame.slots slots.src := by simp [st₂, frame₂]
    have d₂ : st₂.frame.slots (N + 1 + 1) = st.frame.slots slots.dst := by simp [st₂, frame₂]
    have ready : c.Ready ctx [N] (fun i => copy.after (8 * i)) st₂ := by
      refine ⟨rfl, show copy.size / 8 < 2 ^ 64 by omega, by simp [c]; omega, fun i s lt at_ => ?_⟩
      change i < copy.size / 8 at lt
      have src := at_.addrs (N + 1) (by simp [c])
      have dst := at_.addrs (N + 1 + 1) (by simp [c])
      rw [s₂] at src; rw [d₂] at dst
      obtain ⟨frame', copied, same⟩ := PiecesRun.reaches (ctx := ctx) (copy := copy) (st := s)
        (r := ⟨N, N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset, 8 * i, 8⟩)
        ⟨rfl, ok, by dsimp only; omega, at_.mem,
          by dsimp only; rw [src, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by dsimp only; rw [dst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      rw [show PiecesRun.code _ = [.load N .w8 (.slot (N + 1)) slots.srcOffset,
        .store .w8 (.slot (N + 1 + 1)) slots.dstOffset (.slot N)] by
          simp [PiecesRun.code, pieces]] at copied
      exact ⟨frame', by simpa [Nat.mul_add] using copied, same⟩
    have start : c.At [N] (fun i => copy.after (8 * i)) st₂ st₃ 0 :=
      ⟨by simp [st₃, st₂, mem, ByteCopy.after_zero], rfl, rfl, by simp [st₃, c],
        by simp [st₃, c], (SameBut.refl _ _).set (by simp [c]) _⟩
    obtain ⟨st₄, looped, at_⟩ := WordLoop.reaches ready start
    have head := Reaches.seqs_append (ys := [_]) moved
      (Reaches.seqs_cons (ss := [.block (.loop c.body)]) (Reaches.mov st₂ _ (.imm 0)) looped)
    obtain ⟨mem₄, world₄, cost₄, addrs₄, -, same₄⟩ := at_
    have src₄ := addrs₄ (N + 1) (by simp [c])
    have dst₄ := addrs₄ (N + 1 + 1) (by simp [c])
    simp only [c] at mem₄ src₄ dst₄
    -- what the loop leaves below the first free slot
    have kept : ∀ n, n < N → st₄.frame.slots n = st.frame.slots n := fun n lt => by
      rw [same₄.2 n (by simp [c]; omega)]
      simp [st₂, frame₂, show n ≠ N + 1 by omega, show n ≠ N + 1 + 1 by omega]
    by_cases tailZero : copy.size % 8 = 0
    · -- no bytes are left over
      refine ⟨st₄, ?_, ⟨kept, by rw [same₄.1]; rfl, ?_, world₄, cost₄⟩⟩
      · rw [tailZero]; exact Reaches.seqs_append head (Reaches.skip st₄)
      · rw [mem₄]; congr 1; omega
    -- the bytes left over are copied piece by piece
    obtain ⟨frame', tail, same⟩ := PiecesRun.reaches (ctx := ctx) (copy := copy)
      (r := ⟨N, N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset, 8 * (copy.size / 8),
        copy.size % 8⟩) (st := st₄)
      ⟨rfl, ok, by dsimp only; omega, mem₄, by
        dsimp only; rw [src₄, s₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, by
        dsimp only; rw [dst₄, d₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    refine ⟨_, Reaches.seqs_append head tail, ⟨fun n lt => ?_, ?_, ?_, world₄, cost₄⟩⟩
    · rw [same.2 n (by simp; omega)]; exact kept n lt
    all_goals simp [same.1, same₄.1, st₂, frame₂, Nat.div_add_mod]

/-! ## `zeroBytes` -/

theorem writeBytes_zeros (mem : Memory) (addr m n : Nat) :
    (mem.writeBytes addr (Layout.zeros m)).writeBytes (addr + m) (Layout.zeros n) =
      mem.writeBytes addr (Layout.zeros (m + n)) := by
  simpa [Layout.zeros, List.replicate_append_replicate] using
    writeBytes_append mem addr (Layout.zeros m) (Layout.zeros n)

/-- The stores of zeros over the pieces of a run of `count` bytes write zeros over the run. -/
theorem zeroPieces_reaches {ctx : Flat.Ctx 64} {st : Flat.State 64} {base off count addr : Nat}
    (at_ : 0 < count → (st.frame.slots base).toNat + off = addr)
    (fits : 0 < count → addr + count ≤ 2 ^ 64)
    (writable : st.mem.writable addr count = true) :
    Reaches ctx (seqs ((pieces count).map fun x => .store x.2 (.slot base) (off + x.1) (.imm 0)))
      st { st with mem := st.mem.writeBytes addr (Layout.zeros count) } := by
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' =>
    st' = { st with mem := st.mem.writeBytes addr (Layout.zeros (covered done)) }
  have step : ∀ done x rest mid, done ++ x :: rest = pieces count → P done mid →
      ∃ st', Reaches ctx (seqs [.store x.2 (.slot base) (off + x.1) (.imm 0)]) mid st' ∧
        P (done ++ [x]) st' := by
    rintro done ⟨o, width⟩ rest mid split rfl
    obtain ⟨at', inside, grown⟩ := pieces_at split
    dsimp only at at' inside grown ⊢
    have at_ := at_ (by have := Width.bytes_pos width; omega)
    have fits := fits (by have := Width.bytes_pos width; omega)
    have stored := Reaches.store (ctx := ctx) (width := width) (base := .slot base)
      (offset := off + o) (src := .imm 0) (addr := addr + o)
      (st := { st with mem := st.mem.writeBytes addr (Layout.zeros (covered done)) })
      (effectiveAddr_ofNat (w := 64) (base := (st.frame.slots base).toNat) (offset := off + o)
        (by have := Width.bytes_pos width; omega) rfl |>.trans (by omega))
      (by simpa using writable_within writable (show o + width.bytes ≤ count by omega))
    refine ⟨_, stored, ?_⟩
    have zero : Memory.natBytes 0 width.bytes = Layout.zeros width.bytes := by
      cases width <;> decide
    simp only [P]
    rw [grown]
    simp only [Flat.Operand.eval, BitVec.toNat_ofNat, Nat.zero_mod, Memory.writeNat, zero, at',
      writeBytes_zeros]
  obtain ⟨st', run, rfl⟩ := Reaches.flatMap (ctx := ctx) (fun x =>
    [Flat.Stmt.store x.2 (.slot base) (off + x.1) (.imm 0)]) (pieces count) P step (st := st)
    (by simp [P, covered, Layout.zeros, writeBytes_nil])
  rw [List.map_eq_flatMap]
  simpa [P, covered_pieces] using run

/-- What `zeroBytes` needs of the state it runs from: the address slot was allocated before,
and the run does not wrap and may be written. This is proof-only evidence. -/
structure ZeroReady {w : Nat} (alloc : Alloc) (st : Flat.State w) (size dst offset : Nat) :
    Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the address slot was allocated before -/
  below : dst < alloc.nextSlot
  /-- the run, if it has any bytes, ends at most at `2 ^ 64` -/
  fits : 0 < size → (st.frame.slots dst).toNat + offset + size ≤ 2 ^ 64
  /-- the run may be written -/
  writable : st.mem.writable ((st.frame.slots dst).toNat + offset) size = true

/-- `zeroBytes` writes zeros over its run and changes no slot allocated before it, zeroing a
long run's 8-byte words in a loop first. -/
theorem zeroBytes_reaches {alloc after : Alloc} {size dst offset : Nat} {code : Flat.Stmt}
    (lowered : zeroBytes size dst offset alloc = .ok (code, after))
    (ready : ZeroReady alloc st size dst offset) : ∃ st', Reaches ctx code st st' ∧
      OnlyFresh alloc { st with mem := (st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
        (Layout.zeros size)) } st' := by
  obtain ⟨bits, below, fits, writable⟩ := ready
  subst bits
  simp only [zeroBytes] at lowered
  split at lowered
  · -- a short run is zeroed piece by piece
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨_, zeroPieces_reaches (fun _ => rfl) fits writable, OnlyFresh.refl _ _⟩
  -- a long run is zeroed a word at a time, and then its last bytes piece by piece
  simp only [M.bind_ok, freshSlot_ok, wordLoop, M.pure_ok] at lowered
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩ :=
    lowered
  have fits := fits (by simp [unrollLimit] at *; omega)
  let N := alloc.nextSlot
  let x := (st.frame.slots dst).toNat
  let c : WordLoop := ⟨N + 1, N + 1 + 1, [N], .store .w8 (.slot N) offset (.imm 0), size / 8⟩
  let memAt : Nat → Memory := fun i => st.mem.writeBytes (x + offset) (Layout.zeros (8 * i))
  let st₂ : Flat.State 64 := { st with frame := st.frame.set N (st.frame.slots dst) }
  let st₃ : Flat.State 64 := { st₂ with frame := st₂.frame.set (N + 1) 0 }
  have ready : c.Ready ctx [] memAt st₂ := by
    refine ⟨rfl, show size / 8 < 2 ^ 64 by omega, by simp [c]; omega, fun i s lt at_ => ?_⟩
    change i < size / 8 at lt
    have addr := at_.addrs N (by simp [c])
    simp only [st₂, Frame.set_slots, ite_true] at addr
    have stored := zeroPieces_reaches (ctx := ctx) (st := s) (base := N) (off := offset)
      (count := 8) (addr := x + offset + 8 * i)
      (fun _ => by rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (fun _ => by omega)
      (by rw [at_.mem]; simpa [memAt, Nat.add_assoc] using
        writable_within writable (show 8 * i + 8 ≤ size by omega))
    refine ⟨s.frame, ?_, SameBut.refl _ _⟩
    have joined := writeBytes_zeros st.mem (x + offset) (8 * i) 8
    rw [at_.mem] at stored
    simpa [c, seqs, pieces, memAt, joined, Nat.mul_add] using stored
  have start : c.At [] memAt st₂ st₃ 0 :=
    ⟨by simp [st₃, st₂, memAt, Layout.zeros, writeBytes_nil], rfl, rfl,
      by simp [st₃, c], by simp [st₃, c], (SameBut.refl _ _).set (by simp [c]) _⟩
  obtain ⟨st₄, looped, mem₄, world₄, cost₄, addrs₄, -, same₄⟩ := WordLoop.reaches ready start
  have head := Reaches.seqs_cons (ss := [_]) (Reaches.mov st N (.slot dst))
    (Reaches.seqs_cons (ss := [.block (.loop c.body)]) (Reaches.mov st₂ _ (.imm 0)) looped)
  have addr₄ := addrs₄ N (by simp [c])
  simp only [c, st₂, Frame.set_slots, ite_true] at addr₄ mem₄
  have tail := zeroPieces_reaches (ctx := ctx) (st := st₄) (base := N) (off := offset)
    (count := size % 8) (addr := x + offset + 8 * (size / 8))
    (fun pos => by rw [addr₄, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (fun _ => by omega)
    (by rw [mem₄]; simpa [memAt, Nat.add_assoc] using
      writable_within writable (show 8 * (size / 8) + size % 8 ≤ size by omega))
  refine ⟨_, Reaches.seqs_append head tail, ⟨fun n lt => ?_, ?_, ?_, world₄, cost₄⟩⟩
  · rw [same₄.2 n (by simp [c]; omega)]; simp [st₂, show n ≠ N by omega]
  · simp [same₄.1, st₂]
  · simp only [mem₄, memAt]; rw [writeBytes_zeros, Nat.div_add_mod]

end Millipede.Lower.Sim
