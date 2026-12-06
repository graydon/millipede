module

public import Millipede.Compile.LowerSimFresh

/-!
# Straight-line code over bytes

`lower` moves values between slots and memory with a few pieces of straight-line code:
`bytesToWord` reads a number from a run of bytes, and `copyBytes` copies a run of bytes, piece by
piece or, for a long run, in a Flat loop over its words. This file proves what that code does.
`bytesToWord_reaches` shows that `bytesToWord` leaves the little-endian number of the bytes in its
slot, and `copyBytes_reaches` that `copyBytes` writes the source's bytes over the destination,
each changing nothing else but temporaries.

Both rest on `Reaches`, which says that some run of a statement falls through from one state to
another, and on `pieces_tiles`, which says that the pieces of a run of bytes cover it in order
with no gap.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Runs that fall through -/

/-- Some run of the Flat statement `code` from `st` falls through to `st'`. -/
def Reaches {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st st' : Flat.State w) : Prop :=
  ∃ fuel, Flat.exec ctx fuel code st = .normal st'

variable {w : Nat} {ctx : Flat.Ctx w}

theorem Reaches.seq {a b : Flat.Stmt} {st mid st' : Flat.State w} (first : Reaches ctx a st mid)
    (second : Reaches ctx b mid st') : Reaches ctx (.seq a b) st st' :=
  let ⟨_, e₁⟩ := first
  let ⟨_, e₂⟩ := second
  ⟨_, exec_seq_normal e₁ e₂ (by simp)⟩

theorem Reaches.skip (st : Flat.State w) : Reaches ctx .skip st st := ⟨1, rfl⟩

theorem Reaches.skip_inv {st st' : Flat.State w} (h : Reaches ctx .skip st st') : st' = st := by
  obtain ⟨fuel, h⟩ := h
  cases fuel with
  | zero => simp [Flat.exec] at h
  | succ fuel => simp only [Flat.exec, Flat.execSimple, Flat.Outcome.normal.injEq] at h; exact h.symm

theorem Reaches.seqs_cons {s : Flat.Stmt} {ss : List Flat.Stmt} {st mid st' : Flat.State w}
    (first : Reaches ctx s st mid) (rest : Reaches ctx (seqs ss) mid st') :
    Reaches ctx (seqs (s :: ss)) st st' := by
  cases ss with
  | nil => rw [rest.skip_inv]; exact first
  | cons _ _ => exact first.seq rest

theorem Reaches.seqs_append {xs ys : List Flat.Stmt} {st mid st' : Flat.State w}
    (first : Reaches ctx (seqs xs) st mid) (second : Reaches ctx (seqs ys) mid st') :
    Reaches ctx (seqs (xs ++ ys)) st st' := by
  induction xs generalizing st with
  | nil =>
    have same := (first : Reaches ctx .skip st mid).skip_inv
    subst same
    exact second
  | cons x xs ih =>
    cases xs with
    | nil => exact Reaches.seqs_cons first second
    | cons y ys' =>
      obtain ⟨fuel, h⟩ := first
      cases fuel with
      | zero => simp [Flat.exec] at h
      | succ fuel =>
        rw [show seqs (x :: y :: ys') = .seq x (seqs (y :: ys')) from rfl] at h
        simp only [Flat.exec] at h
        cases hx : Flat.exec ctx fuel x st with
        | normal m => rw [hx] at h; exact Reaches.seqs_cons ⟨fuel, hx⟩ (ih ⟨fuel, h⟩)
        | _ => rw [hx] at h; cases h

/-- Running the code of each element of a list in turn keeps a property of the elements done so
far when the code of each element keeps it. -/
theorem Reaches.flatMapFrom {α : Type} (f : α → List Flat.Stmt) (all : List α)
    (P : List α → Flat.State w → Prop)
    (step : ∀ done x rest st, done ++ x :: rest = all → P done st →
      ∃ st', Reaches ctx (seqs (f x)) st st' ∧ P (done ++ [x]) st') :
    ∀ (rest done : List α) (st : Flat.State w), done ++ rest = all → P done st →
      ∃ st', Reaches ctx (seqs (rest.flatMap f)) st st' ∧ P all st'
  | [], done, st, split, h => ⟨st, Reaches.skip st, by simpa [← split] using h⟩
  | x :: rest, done, st, split, h => by
    obtain ⟨mid, run, hmid⟩ := step done x rest st split h
    obtain ⟨st', runRest, hst'⟩ :=
      Reaches.flatMapFrom f all P step rest (done ++ [x]) mid (by simp [← split]) hmid
    exact ⟨st', by rw [List.flatMap_cons]; exact run.seqs_append runRest, hst'⟩

/-- Running the code of each element of a list in turn ends with a property of the whole list
when the code of each element extends it from the elements before. -/
theorem Reaches.flatMap {α : Type} (f : α → List Flat.Stmt) (all : List α)
    (P : List α → Flat.State w → Prop)
    (step : ∀ done x rest st, done ++ x :: rest = all → P done st →
      ∃ st', Reaches ctx (seqs (f x)) st st' ∧ P (done ++ [x]) st')
    {st : Flat.State w} (start : P [] st) :
    ∃ st', Reaches ctx (seqs (all.flatMap f)) st st' ∧ P all st' :=
  Reaches.flatMapFrom f all P step all [] st rfl start

theorem Reaches.tick (st : Flat.State w) (n : Nat) :
    Reaches ctx (.tick n) st { st with cost := st.cost + n } := ⟨1, rfl⟩

theorem Reaches.mov (st : Flat.State w) (dst : Nat) (src : Flat.Operand) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst (src.eval st.frame) } :=
  ⟨1, rfl⟩

theorem Reaches.bin (st : Flat.State w) (dst : Nat) (op : Flat.BinOp) (lhs rhs : Flat.Operand) :
    Reaches ctx (.bin dst op lhs rhs) st
      { st with frame := st.frame.set dst (op.eval (lhs.eval st.frame) (rhs.eval st.frame)) } :=
  ⟨1, rfl⟩

theorem Reaches.frameAddr (st : Flat.State w) (dst offset : Nat) :
    Reaches ctx (.frameAddr dst offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.frame.dataAddr + offset)) } :=
  ⟨1, rfl⟩

theorem Reaches.load {st : Flat.State w} {dst : Nat} {width : Flat.Width} {base : Flat.Operand}
    {offset addr : Nat} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (readable : st.mem.readable addr width.bytes = true) :
    Reaches ctx (.load dst width base offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.mem.readNat addr width.bytes)) } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, loadWord, at_, readable]⟩

theorem Reaches.store {st : Flat.State w} {width : Flat.Width} {base : Flat.Operand}
    {offset addr : Nat} {src : Flat.Operand} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (writable : st.mem.writable addr width.bytes = true) :
    Reaches ctx (.store width base offset src) st
      { st with mem := st.mem.writeNat addr width.bytes (src.eval st.frame).toNat } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, storeWord, at_, writable]⟩

/-! ## Pieces of a run of bytes -/

/-- The pieces `ps` cover the bytes from offset `start` to offset `stop` in order, each piece
starting where the one before it ends. -/
def Tiles : List (Nat × Flat.Width) → Nat → Nat → Prop
  | [], start, stop => start = stop
  | (o, width) :: ps, start, stop => o = start ∧ Tiles ps (start + width.bytes) stop

theorem Tiles.append : ∀ {xs ys : List (Nat × Flat.Width)} {a b c : Nat},
    Tiles xs a b → Tiles ys b c → Tiles (xs ++ ys) a c
  | [], _, _, _, _, h₁, h₂ => by simp only [Tiles] at h₁; subst h₁; exact h₂
  | (o, width) :: xs, _, _, _, _, ⟨ho, h₁⟩, h₂ => ⟨ho, Tiles.append h₁ h₂⟩

theorem Tiles.words : ∀ n : Nat,
    Tiles ((List.range n).map fun i => (8 * i, Flat.Width.w8)) 0 (8 * n)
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

/-- Every piece of a run lies inside it and is at most a word. -/
theorem Tiles.within : ∀ {ps : List (Nat × Flat.Width)} {start stop : Nat}, Tiles ps start stop →
    ∀ p ∈ ps, start ≤ p.1 ∧ p.1 + p.2.bytes ≤ stop
  | [], _, _, _, _, h => by simp at h
  | (o, width) :: ps, start, stop, ⟨ho, rest⟩, p, mem => by
    have restWithin := Tiles.within rest
    have bound : start + width.bytes ≤ stop := by
      cases ps with
      | nil => simp only [Tiles] at rest; omega
      | cons q qs => have := restWithin q (by simp); omega
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨by simp [ho], by simp [ho]; omega⟩
    · have := restWithin p mem; omega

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

theorem readBytes_add (mem : Memory) (addr m n : Nat) :
    mem.readBytes addr (m + n) = mem.readBytes addr m ++ mem.readBytes (addr + m) n := by
  simp only [Memory.readBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc]

theorem bytesToNat_append (xs ys : List UInt8) :
    Layout.bytesToNat (xs ++ ys) = Layout.bytesToNat xs + 256 ^ xs.length * Layout.bytesToNat ys := by
  induction xs with
  | nil => simp [Layout.bytesToNat]
  | cons x xs ih => simp only [List.cons_append, Layout.bytesToNat, ih, List.length_cons]; grind

theorem bytesToNat_lt (xs : List UInt8) : Layout.bytesToNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [Layout.bytesToNat]
  | cons x xs ih =>
    simp only [Layout.bytesToNat, List.length_cons, Nat.pow_succ]
    have : x.toNat < 256 := x.toNat_lt_size
    have : Layout.bytesToNat xs + 1 ≤ 256 ^ xs.length := ih
    have : 256 * (Layout.bytesToNat xs + 1) ≤ 256 * 256 ^ xs.length := Nat.mul_le_mul_left _ this
    omega

/-- Or-ing a number shifted above another below `2 ^ shift` adds them. -/
theorem ofNat_or_shiftLeft {low high shift : Nat} (lowLt : low < 2 ^ shift)     (fits : low + high * 2 ^ shift < 2 ^ 64) :
    BitVec.ofNat 64 low ||| BitVec.ofNat 64 high <<< shift = BitVec.ofNat 64 (low + high * 2 ^ shift) := by
  apply BitVec.eq_of_toNat_eq
  have highFits : high * 2 ^ shift < 2 ^ 64 := by omega
  have highLt : high < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos high with h | h
    · rw [h]; exact Nat.two_pow_pos _
    · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right high (Nat.two_pow_pos shift)) highFits
  have lowLt64 : low < 2 ^ 64 := by omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lowLt64,
    Nat.mod_eq_of_lt highLt, Nat.shiftLeft_eq, Nat.mod_eq_of_lt highFits, Nat.mod_eq_of_lt fits]
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lowLt, Nat.shiftLeft_eq]
  omega

/-- The number of bytes a list of pieces covers. -/
def covered (ps : List (Nat × Flat.Width)) : Nat := (ps.map (·.2.bytes)).sum

theorem Tiles.stop : ∀ {ps : List (Nat × Flat.Width)} {start stop : Nat}, Tiles ps start stop →
    stop = start + covered ps
  | [], _, _, h => by simp only [Tiles] at h; simp [covered, h]
  | (o, width) :: ps, start, stop, ⟨_, h⟩ => by
    rw [Tiles.stop h]; simp [covered]; omega

/-- A piece of the pieces of a run of `size` bytes starts where the pieces before it end, and
ends inside the run. -/
theorem pieces_at {size : Nat} {done rest : List (Nat × Flat.Width)} {x : Nat × Flat.Width}
    (split : done ++ x :: rest = pieces size) :
    x.1 = covered done ∧ x.1 + x.2.bytes ≤ size ∧ covered (done ++ [x]) = x.1 + x.2.bytes := by
  have tiles := pieces_tiles size
  rw [← split] at tiles
  have before := (Tiles.split tiles).1
  have within := Tiles.within tiles x (by simp)
  refine ⟨by simpa using Tiles.stop before, within.2, ?_⟩
  simp only [covered, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  have := Tiles.stop before
  simp only [covered, Nat.zero_add] at this
  omega

theorem Width.bytes_pos (width : Flat.Width) : 0 < width.bytes := by cases width <;> decide

theorem readable_within {mem : Memory} {addr count : Nat} (h : mem.readable addr count = true)
    {start len : Nat} (inside : start + len ≤ count) : mem.readable (addr + start) len = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  have := h (start + i) (by omega)
  rwa [Nat.add_assoc]

theorem writable_within {mem : Memory} {addr count : Nat} (h : mem.writable addr count = true)
    {start len : Nat} (inside : start + len ≤ count) : mem.writable (addr + start) len = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at h ⊢
  intro i hi
  have := h (start + i) (by omega)
  rwa [Nat.add_assoc]

/-- The address `offset` bytes past a word that holds `base` is `base + offset` when that does not
wrap. -/
theorem effectiveAddr_ofNat {w base offset : Nat} (fits : base + offset < 2 ^ w)
    {word : Word w} (h : word.toNat = base) : effectiveAddr word offset = base + offset := by
  simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt fits]

@[simp] theorem Frame.set_slots {w : Nat} (frame : Flat.Frame w) (n m : Nat) (v : Word w) :
    (frame.set n v).slots m = if m = n then v else frame.slots m := rfl

@[simp] theorem Frame.set_dataAddr {w : Nat} (frame : Flat.Frame w) (n : Nat) (v : Word w) :
    (frame.set n v).dataAddr = frame.dataAddr := rfl

/-! ## Reading a number -/

/-- What `bytesToWord` needs of the state it runs from: its address slot and its target slot were
allocated before it and differ, the run of at most 8 bytes from the address in the slot plus the
offset is readable, and it ends below `2 ^ 64`. This is proof-only evidence. -/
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
theorem orPiece (mem : Memory) (base o count : Nat) (fits : o + count ≤ 8) :
    BitVec.ofNat 64 (Layout.bytesToNat (mem.readBytes base o)) |||
      BitVec.ofNat 64 (Layout.bytesToNat (mem.readBytes (base + o) count)) <<< (8 * o) =
      BitVec.ofNat 64 (Layout.bytesToNat (mem.readBytes base (o + count))) := by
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

/-- `bytesToWord` leaves in its target slot the little-endian number of the bytes it reads, and
changes no other slot allocated before it. The proof runs the pieces in order: after the pieces
that cover the first `c` bytes, the target holds the number of those bytes, and the next piece's
bytes, shifted up by `8 * c` bits, are or-ed into it, which adds them because the number so far is
below `2 ^ (8 * c)`. -/
theorem bytesToWord_reaches {alloc after : Alloc} {size src offset dst : Nat} {code : Flat.Stmt}
    (lowered : bytesToWord size src offset dst alloc = .ok (code, after))
    {st : Flat.State w} (ok : WordReadOk alloc st size src offset dst) :
    ∃ st', Reaches ctx code st st' ∧
      OnlyFresh alloc { st with frame := st.frame.set dst (BitVec.ofNat w
        (Layout.bytesToNat (st.mem.readBytes ((st.frame.slots src).toNat + offset) size))) } st' := by
  obtain ⟨bits, srcLt, dstLt, apart, small, fits, readable⟩ := ok
  subst bits
  simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
  have srcWord := st.frame.slots src
  generalize hbase : (st.frame.slots src).toNat + offset = base at fits readable ⊢
  -- after the pieces that cover `c` bytes, the target holds the number of those bytes
  let numberOf : List (Nat × Flat.Width) → Word 64 := fun done =>
    BitVec.ofNat 64 (Layout.bytesToNat (st.mem.readBytes base (covered done)))
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' =>
    OnlyFresh alloc { st with frame := st.frame.set dst (numberOf done) } st' ∧
      st'.frame.slots dst = numberOf done
  have step : ∀ done x rest mid, done ++ x :: rest = pieces size → P done mid →
      ∃ st', Reaches ctx (seqs
        [Flat.Stmt.load alloc.nextSlot x.snd (Flat.Operand.slot src) (offset + x.fst),
          Flat.Stmt.bin alloc.nextSlot Flat.BinOp.shl (Flat.Operand.slot alloc.nextSlot)
            (Flat.Operand.imm (8 * x.fst)),
          Flat.Stmt.bin dst Flat.BinOp.bor (Flat.Operand.slot dst)
            (Flat.Operand.slot alloc.nextSlot)]) mid st' ∧ P (done ++ [x]) st' := by
    rintro done ⟨o, width⟩ rest mid split ⟨fresh, target⟩
    obtain ⟨at_, inside, grown⟩ := pieces_at split
    dsimp only at at_ inside grown ⊢
    have widthPos := Width.bytes_pos width
    have tNe : dst ≠ alloc.nextSlot := Nat.ne_of_lt dstLt
    have srcSame : mid.frame.slots src = st.frame.slots src := by
      simpa [Ne.symm apart] using fresh.slots src srcLt
    have addr : effectiveAddr ((Flat.Operand.slot src).eval mid.frame) (offset + o) = base + o := by
      rw [← hbase, Nat.add_assoc]
      exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, srcSame])
    have midMem : mid.mem = st.mem := fresh.mem
    have loaded := Reaches.load (ctx := ctx) (st := mid) (dst := alloc.nextSlot)
      (width := width) addr (by rw [midMem]; exact readable_within readable (by omega))
    refine ⟨_, Reaches.seqs_cons loaded (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
      (Reaches.bin _ _ _ _ _)), ?_⟩
    -- the new piece's bytes, shifted above the bytes so far, are or-ed into the target
    have shiftMod : (BitVec.ofNat 64 (8 * o)).toNat % 64 = 8 * o := by
      simp only [BitVec.toNat_ofNat]; omega
    have value : Flat.BinOp.eval .bor (numberOf done) (Flat.BinOp.eval .shl
        (BitVec.ofNat 64 (mid.mem.readNat (base + o) width.bytes)) (BitVec.ofNat 64 (8 * o))) =
        numberOf (done ++ [(o, width)]) := by
      simp only [numberOf, Flat.BinOp.eval, shiftMod, midMem, readNat_eq_bytesToNat, grown, ← at_]
      exact orPiece st.mem base o width.bytes (by omega)
    constructor
    · refine ⟨fun n lt => ?_, fresh.dataAddr, fresh.mem, fresh.world, fresh.cost⟩
      have below := fresh.slots n lt
      have ne : n ≠ alloc.nextSlot := Nat.ne_of_lt lt
      simp only [Frame.set_slots, ne, ite_false, Flat.Operand.eval, ite_true, tNe] at below ⊢
      split
      · next h => subst h; rw [target]; exact value
      · next h => simpa [h] using below
    · simp only [Frame.set_slots, ite_true, Flat.Operand.eval, tNe, ite_false, target]
      exact value
  obtain ⟨st', run, done, -⟩ := Reaches.flatMap (ctx := ctx) _ (pieces size) P step
    (st := { st with frame := st.frame.set dst (BitVec.ofNat 64 0) })
    ⟨OnlyFresh.refl _ _ |> fun h => by simpa [numberOf, covered, Memory.readBytes,
      Layout.bytesToNat] using h, by simp [numberOf, covered, Memory.readBytes, Layout.bytesToNat]⟩
  refine ⟨st', Reaches.seqs_cons (Reaches.mov st dst (.imm 0)) run, ?_⟩
  have whole : covered (pieces size) = size := by simpa using (Tiles.stop (pieces_tiles size)).symm
  simpa [numberOf, whole] using done

/-! ## Values in memory -/

/-- Chunks that each take `size` bytes, made by a step that may fail, take `size` bytes per
element together. -/
theorem mapM_flatten_length {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List α) (chunks : List (List UInt8)), xs.mapM f = some chunks →
      chunks.flatten.length = xs.length * size
  | [], chunks, h => by simp at h; subst h; simp
  | x :: xs, chunks, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨chunk, hx, rest, hrest, rfl⟩ := h
    simp only [List.flatten_cons, List.length_append, each x chunk hx,
      mapM_flatten_length each xs rest hrest, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

mutual
/-- A value's bytes with its references as addresses take its type's size. -/
theorem Ty.encodeIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (ty : Ty) → ∀ v bytes, Ty.encodeIn width homeOf ty v = some bytes → bytes.length = ty.size width
  | .unit, v, bytes, h => by cases v <;> simp [Ty.encodeIn] at h; subst h; rfl
  | .scalar s, v, bytes, h => (Layout.roundTrip width (.scalar s) v bytes h).1
  | .arr elem len, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    rename_i elems
    split at h
    · next same =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨chunks, hchunks, rfl⟩ := h
      rw [mapM_flatten_length (Ty.encodeIn_length width homeOf elem) elems chunks hchunks, same]
      rfl
    · simp at h
  | .struct fields _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have ends := TyList.encodeFieldsIn_length width homeOf fields _ 0 inner hinner
    have round := Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
      (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [List.length_append, Layout.zeros_length, Ty.size, Ty.shape, Layout.structShape]
      at ends ⊢
    omega
  | .enum payloads _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h
    · next fits =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨payload, hpayload, rfl⟩ := h
      exact (Layout.enumBytes_spec width _ fits
        (TyList.encodeAtIn_length width homeOf payloads _ _ payload hpayload)).size
    · simp at h
  | .ref _ _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    simp [Ty.size, Ty.shape]
  | .slice _ _, _, _, h => by simp [Ty.encodeIn] at h
  | .slots elem len, v, bytes, h => (Layout.roundTrip width (.slots elem len) v bytes h).1
/-- A structure's fields from `offset`, with references as addresses, end where the last field
ends. -/
theorem TyList.encodeFieldsIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (fields : TyList) → ∀ vs offset bytes,
      TyList.encodeFieldsIn width homeOf fields vs offset = some bytes →
      offset + bytes.length = Layout.fieldsEnd (fields.shapes width) offset
  | .nil, vs, offset, bytes, h => by
    cases vs <;> simp [TyList.encodeFieldsIn] at h
    subst h; simp [Layout.fieldsEnd, TyList.shapes]
  | .cons t ts, [], _, _, h => by simp [TyList.encodeFieldsIn] at h
  | .cons t ts, v :: rest, offset, bytes, h => by
    simp only [TyList.encodeFieldsIn] at h
    split at h
    · next here later hhere hlater =>
      simp only [Option.some.injEq] at h
      subst h
      have hstart := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
      have hlen := Ty.encodeIn_length width homeOf t v here hhere
      have llen := TyList.encodeFieldsIn_length width homeOf ts rest _ later hlater
      simp only [Ty.size, Ty.align] at *
      simp [TyList.shapes, Layout.fieldsEnd]
      omega
    · simp at h
/-- The payload of constructor `tag`, with references as addresses, fits in the largest
payload. -/
theorem TyList.encodeAtIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (payloads : TyList) → ∀ tag v bytes,
      TyList.encodeAtIn width homeOf payloads tag v = some bytes →
      bytes.length ≤ Layout.maxSize (payloads.shapes width)
  | .nil, _, _, _, h => by simp [TyList.encodeAtIn] at h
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
theorem Ty.encodeIn_eq (width : Width) (homeOf : Path → Option PathHome) :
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
theorem TyList.encodeAtIn_eq (width : Width) (homeOf : Path → Option PathHome) :
    (payloads : TyList) → Ty.holdsRef.TyList.holdsRef payloads = false → ∀ tag v,
      TyList.encodeAtIn width homeOf payloads tag v = payloads.encodeAt width tag v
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

/-- A run that ends does so with any more fuel. -/
theorem exec_more {code : Flat.Stmt} {st : Flat.State w} {out : Flat.Outcome w} {fuel more : Nat}
    (h : Flat.exec ctx fuel code st = out) (fueled : out ≠ .outOfFuel) (le : fuel ≤ more) :
    Flat.exec ctx more code st = out := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Flat.exec_fuel_mono _ _ _ _ _ (by rw [h]; exact fueled), h]

theorem Reaches.ends {code : Flat.Stmt} {st st' : Flat.State w} (h : Reaches ctx code st st') :
    Ends ctx code st (.normal st') := ⟨by simp, h⟩

theorem Ends.seq_normal {a b : Flat.Stmt} {st mid : Flat.State w} {out : Flat.Outcome w}
    (first : Reaches ctx a st mid) (second : Ends ctx b mid out) : Ends ctx (.seq a b) st out :=
  let ⟨_, e₁⟩ := first
  let ⟨fueled, _, e₂⟩ := second
  ⟨fueled, _, exec_seq_normal e₁ e₂ fueled⟩

theorem Ends.seq_stop {a b : Flat.Stmt} {st : Flat.State w} {out : Flat.Outcome w}
    (first : Ends ctx a st out) (stops : ∀ mid, out ≠ .normal mid) : Ends ctx (.seq a b) st out :=
  let ⟨fueled, _, e⟩ := first
  ⟨fueled, _, exec_seq_stop e stops⟩

theorem Ends.seqs_cons {s y : Flat.Stmt} {ys : List Flat.Stmt} {st mid : Flat.State w}
    {out : Flat.Outcome w} (first : Reaches ctx s st mid) (rest : Ends ctx (seqs (y :: ys)) mid out) :
    Ends ctx (seqs (s :: y :: ys)) st out :=
  Ends.seq_normal first rest

theorem Ends.seqs_stop {s : Flat.Stmt} {ys : List Flat.Stmt} {st : Flat.State w}
    {out : Flat.Outcome w} (first : Ends ctx s st out) (stops : ∀ mid, out ≠ .normal mid) :
    Ends ctx (seqs (s :: ys)) st out := by
  cases ys with
  | nil => exact first
  | cons _ _ => exact Ends.seq_stop first stops

theorem Ends.br (st : Flat.State w) (depth : Nat) : Ends ctx (.br depth) st (.branch depth st) :=
  ⟨by simp, 1, rfl⟩

theorem Ends.ite_false {cond : Flat.Operand} {a b : Flat.Stmt} {st : Flat.State w}
    {out : Flat.Outcome w} (zero : cond.eval st.frame = 0) (h : Ends ctx b st out) :
    Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h
  ⟨fueled, fuel + 1, by simp only [Flat.exec, zero, ↓reduceIte]; exact e⟩

theorem Reaches.ite_true {cond : Flat.Operand} {a b : Flat.Stmt} {st st' : Flat.State w}
    (nonzero : cond.eval st.frame ≠ 0) (h : Reaches ctx a st st') :
    Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by simp only [Flat.exec, nonzero, ↓reduceIte]; exact e⟩

/-- How a `block` ends when its body ends with `out`. -/
def blockExit : Flat.Outcome w → Flat.Outcome w
  | .branch 0 st => .normal st
  | .branch (d + 1) st => .branch d st
  | out => out

/-- How a `loop` ends when its body ends with `out`, which is not `br 0`. -/
def loopExit : Flat.Outcome w → Flat.Outcome w
  | .branch (d + 1) st => .branch d st
  | out => out

theorem Ends.block {body : Flat.Stmt} {st : Flat.State w} {out : Flat.Outcome w}
    (h : Ends ctx body st out) : Ends ctx (.block body) st (blockExit out) := by
  obtain ⟨fueled, fuel, e⟩ := h
  refine ⟨?_, fuel + 1, ?_⟩
  · cases out with
    | branch d _ => cases d <;> simp [blockExit]
    | _ => simp_all [blockExit]
  · simp only [Flat.exec, e]
    cases out with
    | branch d _ => cases d <;> rfl
    | _ => rfl

/-- A loop whose body ends other than by `br 0` ends as `loopExit` says. -/
theorem Ends.loop_exit {body : Flat.Stmt} {st : Flat.State w} {out : Flat.Outcome w}
    (ends : Ends ctx body st out) (notNext : ∀ st', out ≠ .branch 0 st') :
    Ends ctx (.loop body) st (loopExit out) := by
  obtain ⟨fueled, fuel, e⟩ := ends
  refine ⟨?_, fuel + 1, ?_⟩
  · cases out with
    | branch d _ => cases d <;> simp_all [loopExit]
    | _ => simp_all [loopExit]
  · simp only [Flat.exec, e]
    cases out with
    | branch d _ => cases d <;> simp_all [loopExit]
    | _ => rfl

/-- A `loop` whose body, from a state where `inv i` holds, either finishes an iteration by `br 0`
to a state where `inv (i + 1)` holds, which it can do only while `i < count`, or ends some other
way with an outcome `done` accepts, ends that way. The proof is by induction on the iterations
left. -/
theorem Ends.loop {body : Flat.Stmt} (inv : Nat → Flat.State w → Prop)
    (done : Flat.Outcome w → Prop) (count : Nat)
    (step : ∀ i st, i ≤ count → inv i st →
      (i < count ∧ ∃ st', Ends ctx body st (.branch 0 st') ∧ inv (i + 1) st') ∨
      ∃ out, Ends ctx body st out ∧ (∀ st', out ≠ .branch 0 st') ∧ done out) :
    ∀ i st, i ≤ count → inv i st → ∃ out, Ends ctx (.loop body) st (loopExit out) ∧ done out := by
  intro i
  induction h : count - i generalizing i with
  | zero =>
    intro st le holds
    rcases step i st le holds with ⟨lt, -⟩ | ⟨out, ends, notNext, ok⟩
    · omega
    · exact ⟨out, Ends.loop_exit ends notNext, ok⟩
  | succ k ih =>
    intro st le holds
    rcases step i st le holds with ⟨lt, st', ⟨-, fuel, e⟩, next⟩ | ⟨out, ends, notNext, ok⟩
    · obtain ⟨out, ends, ok⟩ := ih (i + 1) (by omega) st' (by omega) next
      obtain ⟨fueled, fuel', e'⟩ := ends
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
  simp only [List.getD_eq_getElem?_getD]
  by_cases first : addr ≤ a ∧ a < addr + xs.length
  · have whole : addr ≤ a ∧ a < addr + (xs.length + ys.length) := by omega
    have notSecond : ¬(addr + xs.length ≤ a ∧ a < addr + xs.length + ys.length) := by omega
    simp only [whole, notSecond, first, ↓reduceIte,
      List.getElem?_append_left (show a - addr < xs.length by omega)]
  · by_cases second : addr + xs.length ≤ a ∧ a < addr + xs.length + ys.length
    · have whole : addr ≤ a ∧ a < addr + (xs.length + ys.length) := by omega
      simp only [second, whole, and_self, ↓reduceIte,
        List.getElem?_append_right (show xs.length ≤ a - addr by omega), Nat.sub_sub]
    · have notWhole : ¬(addr ≤ a ∧ a < addr + (xs.length + ys.length)) := by omega
      simp only [second, first, notWhole, ↓reduceIte]

theorem readBytes_writeBytes_apart (mem : Memory) {addr count at_ : Nat} (data : List UInt8)
    (apart : addr + count ≤ at_ ∨ at_ + data.length ≤ addr) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, Memory.writeBytes]
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  simp only [show ¬(at_ ≤ addr + i ∧ addr + i < at_ + data.length) from by omega, ↓reduceIte]

theorem readNat_writeBytes_apart (mem : Memory) {addr count at_ : Nat} (data : List UInt8)
    (apart : addr + count ≤ at_ ∨ at_ + data.length ≤ addr) :
    (mem.writeBytes at_ data).readNat addr count = mem.readNat addr count := by
  rw [readNat_eq_bytesToNat, readNat_eq_bytesToNat, readBytes_writeBytes_apart _ _ apart]

@[simp] theorem readable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).readable addr count = mem.readable addr count :=
  rfl

@[simp] theorem writable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).writable addr count = mem.writable addr count :=
  rfl

theorem natBytes_bytesToNat : ∀ bytes : List UInt8,
    Memory.natBytes (Layout.bytesToNat bytes) bytes.length = bytes
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, Memory.natBytes_succ, Layout.bytesToNat]
    have : b.toNat < 256 := b.toNat_lt_size
    have div : (b.toNat + 256 * Layout.bytesToNat bs) / 256 = Layout.bytesToNat bs := by omega
    rw [div, natBytes_bytesToNat bs]
    congr 1
    apply UInt8.toNat_inj.1
    simp only [UInt8.toNat_ofNat']
    omega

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

/-- One piece of a copy: the bytes from offset `at_` of the run, as many as `width` holds, read
through the address in slot `srcBase` plus `srcOffset` into slot `temp` and written through the
address in slot `dstBase` plus `dstOffset`. This is data. -/
structure Piece where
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
  /-- the piece's offset in the run -/
  at_ : Nat
  /-- the piece's width -/
  width : Flat.Width

/-- The code of a piece: a load and a store. -/
def Piece.code (p : Piece) : List Flat.Stmt :=
  [.load p.temp p.width (.slot p.srcBase) p.srcOffset,
   .store p.width (.slot p.dstBase) p.dstOffset (.slot p.temp)]

/-- What a piece needs of the state it runs from: the bytes before it are copied, its addresses
are the run's at its offset, and it lies inside the run. This is proof-only evidence. -/
structure Piece.Ready {w : Nat} (copy : ByteCopy) (p : Piece) (st : Flat.State w) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the copy is one that can be made -/
  ok : copy.Ok
  /-- the piece lies inside the run -/
  inside : p.at_ + p.width.bytes ≤ copy.size
  /-- the bytes before the piece are copied -/
  mem : st.mem = copy.after p.at_
  /-- the piece's source address -/
  srcAddr : effectiveAddr (st.frame.slots p.srcBase) p.srcOffset = copy.src + p.at_
  /-- the piece's destination address -/
  dstAddr : effectiveAddr (st.frame.slots p.dstBase) p.dstOffset = copy.dst + p.at_
  /-- the load leaves the destination's address slot alone -/
  apart : p.dstBase ≠ p.temp

/-- A piece copies its bytes, and changes only its temporary slot. -/
theorem Piece.reaches {copy : ByteCopy} {p : Piece} {st : Flat.State w}
    (ready : p.Ready copy st) :
    ∃ word, Reaches ctx (seqs p.code) st
      { st with frame := st.frame.set p.temp word, mem := copy.after (p.at_ + p.width.bytes) } := by
  obtain ⟨bits, ok, inside, mem, srcAddr, dstAddr, apart⟩ := ready
  subst bits
  have widthPos := Width.bytes_pos p.width
  have widthSmall : p.width.bytes ≤ 8 := by cases p.width <;> decide
  -- the source bytes are not among those the copy has written
  have readSame : st.mem.readNat (copy.src + p.at_) p.width.bytes =
      copy.mem.readNat (copy.src + p.at_) p.width.bytes := by
    rw [mem, ByteCopy.after, readNat_writeBytes_apart _ _ (by
      rw [readBytes_length]; rcases ok.apart with h | h | h <;> omega)]
  have loaded := Reaches.load (ctx := ctx) (st := st) (dst := p.temp) (width := p.width)
    (base := .slot p.srcBase) (offset := p.srcOffset) (by simpa [Flat.Operand.eval] using srcAddr)
    (by rw [mem]; simpa [ByteCopy.after] using readable_within ok.readable inside)
  -- the stored word is the source's bytes
  have small : copy.mem.readNat (copy.src + p.at_) p.width.bytes < 2 ^ 64 := by
    rw [readNat_eq_bytesToNat]
    have := bytesToNat_lt (copy.mem.readBytes (copy.src + p.at_) p.width.bytes)
    rw [readBytes_length] at this
    have : (256 : Nat) ^ p.width.bytes ≤ 2 ^ 64 := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have memEq : st.mem.writeNat (copy.dst + p.at_) p.width.bytes
      (BitVec.ofNat 64 (st.mem.readNat (copy.src + p.at_) p.width.bytes)).toNat =
      copy.after (p.at_ + p.width.bytes) := by
    rw [BitVec.toNat_ofNat, readSame, Nat.mod_eq_of_lt small, Memory.writeNat,
      readNat_eq_bytesToNat]
    have back := natBytes_bytesToNat (copy.mem.readBytes (copy.src + p.at_) p.width.bytes)
    rw [readBytes_length] at back
    rw [back, mem, ByteCopy.after]
    have shift := writeBytes_append copy.mem copy.dst (copy.mem.readBytes copy.src p.at_)
      (copy.mem.readBytes (copy.src + p.at_) p.width.bytes)
    rw [readBytes_length] at shift
    rw [shift, ← readBytes_add, ByteCopy.after]
  let word : Word 64 := BitVec.ofNat 64 (st.mem.readNat (copy.src + p.at_) p.width.bytes)
  have stored := Reaches.store (ctx := ctx) (st := { st with frame := st.frame.set p.temp word })
    (width := p.width) (base := .slot p.dstBase) (src := .slot p.temp) (offset := p.dstOffset)
    (by simpa [Flat.Operand.eval, apart] using dstAddr)
    (by simpa [mem, ByteCopy.after] using writable_within ok.writable inside)
  simp only [Flat.Operand.eval, Frame.set_slots, ite_true] at stored
  rw [memEq] at stored
  exact ⟨word, Reaches.seqs_cons loaded stored⟩

/-- The frame `frame'` differs from `frame` at most in the slots `temps`. -/
def SameBut (temps : List Nat) (frame frame' : Flat.Frame w) : Prop :=
  frame'.dataAddr = frame.dataAddr ∧ ∀ n, n ∉ temps → frame'.slots n = frame.slots n

theorem SameBut.refl (temps : List Nat) (frame : Flat.Frame w) : SameBut temps frame frame :=
  ⟨rfl, fun _ _ => rfl⟩

theorem SameBut.trans {temps : List Nat} {f₁ f₂ f₃ : Flat.Frame w} (h₁ : SameBut temps f₁ f₂)
    (h₂ : SameBut temps f₂ f₃) : SameBut temps f₁ f₃ :=
  ⟨h₂.1.trans h₁.1, fun n out => (h₂.2 n out).trans (h₁.2 n out)⟩

theorem SameBut.set {temps : List Nat} {frame frame' : Flat.Frame w} (h : SameBut temps frame frame')
    {n : Nat} (mem : n ∈ temps) (v : Word w) : SameBut temps frame (frame'.set n v) :=
  ⟨h.1, fun m out => by
    have : m ≠ n := fun eq => out (eq ▸ mem)
    simp only [Frame.set_slots, this, ite_false]; exact h.2 m out⟩

theorem SameBut.mono {temps temps' : List Nat} {frame frame' : Flat.Frame w}
    (h : SameBut temps frame frame') (sub : ∀ n ∈ temps, n ∈ temps') : SameBut temps' frame frame' :=
  ⟨h.1, fun n out => h.2 n (fun mem => out (sub n mem))⟩

/-- A run of pieces of a copy: the pieces of `count` bytes from offset `start` of the run, read
through the address in slot `srcBase` plus `srcOffset` and written through the address in slot
`dstBase` plus `dstOffset`, by way of slot `temp`. This is data. -/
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

/-- A run of pieces copies its bytes and changes only its temporary slot. -/
theorem PiecesRun.reaches {copy : ByteCopy} {r : PiecesRun} {st : Flat.State w}
    (ready : r.Ready copy st) :
    ∃ frame', Reaches ctx (seqs r.code) st
      { st with frame := frame', mem := copy.after (r.start + r.count) } ∧
      SameBut [r.temp] st.frame frame' := by
  obtain ⟨bits, ok, inside, mem, srcAt, dstAt, srcApart, dstApart⟩ := ready
  subst bits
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
    have widthPos := Width.bytes_pos width
    have fits := ok.srcFits
    have dstFits := ok.dstFits
    have srcSame : mid.frame.slots r.srcBase = st.frame.slots r.srcBase :=
      same.2 _ (by simp [srcApart])
    have dstSame : mid.frame.slots r.dstBase = st.frame.slots r.dstBase :=
      same.2 _ (by simp [dstApart])
    obtain ⟨word, run⟩ := Piece.reaches (ctx := ctx) (copy := copy)
      (p := ⟨r.temp, r.srcBase, r.srcOffset + o, r.dstBase, r.dstOffset + o, r.start + o, width⟩)
      (st := mid)
      { bits := rfl, ok, inside := by dsimp only; omega
        mem := by rw [midMem, at_]
        srcAddr := by
          dsimp only; rw [srcSame, ← Nat.add_assoc]
          exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega)
        dstAddr := by
          dsimp only; rw [dstSame, ← Nat.add_assoc]
          exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega)
        apart := dstApart }
    refine ⟨_, run, ?_, world, cost, same.set (by simp) word⟩
    dsimp only
    rw [grown, Nat.add_assoc]
  obtain ⟨st', run, stMem, world, cost, same⟩ := Reaches.flatMap (ctx := ctx) _ (pieces r.count)
    P step (st := st) ⟨by simp [covered, mem], rfl, rfl, SameBut.refl _ _⟩
  have whole : covered (pieces r.count) = r.count := by
    simpa using (Tiles.stop (pieces_tiles r.count)).symm
  refine ⟨st'.frame, ?_, same⟩
  have : st' = { st with frame := st'.frame, mem := copy.after (r.start + r.count) } := by
    cases st'; simp_all
  rw [← this]
  exact run

/-! ## Copying in a loop -/

/-- The loop `copyBytes` uses for a long run: its slots and the number of 8-byte words it
copies. This is data. -/
structure CopyLoop where
  /-- the slot the bytes pass through -/
  temp : Nat
  /-- the slot of the source address, advanced by 8 each iteration -/
  src : Nat
  /-- the offset from it -/
  srcOffset : Nat
  /-- the slot of the destination address, advanced by 8 each iteration -/
  dst : Nat
  /-- the offset from it -/
  dstOffset : Nat
  /-- the slot of the iteration counter -/
  counter : Nat
  /-- the slot of the loop's test -/
  test : Nat
  /-- the number of words -/
  words : Nat

/-- The slots the loop writes. -/
def CopyLoop.temps (c : CopyLoop) : List Nat := [c.temp, c.src, c.dst, c.counter, c.test]

/-- The body of the loop, as `wordLoop` writes it. -/
def CopyLoop.body (c : CopyLoop) : Flat.Stmt :=
  seqs [.bin c.test .ult (.slot c.counter) (.imm c.words), .ite (.slot c.test) .skip (.br 1),
    seqs [.load c.temp .w8 (.slot c.src) c.srcOffset,
      .store .w8 (.slot c.dst) c.dstOffset (.slot c.temp)],
    .bin c.src .add (.slot c.src) (.imm 8), .bin c.dst .add (.slot c.dst) (.imm 8),
    .bin c.counter .add (.slot c.counter) (.imm 1), .br 0]

/-- What the loop needs of the state `st₀` it starts from: its address slots hold the run's
addresses, its words lie inside the run, and its slots are distinct. This is proof-only
evidence. -/
structure CopyLoop.Ready {w : Nat} (copy : ByteCopy) (c : CopyLoop) (st₀ : Flat.State w) :
    Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the copy is one that can be made -/
  ok : copy.Ok
  /-- the words lie inside the run -/
  inside : 8 * c.words ≤ copy.size
  /-- the source address -/
  srcAt : (st₀.frame.slots c.src).toNat + c.srcOffset = copy.src
  /-- the destination address -/
  dstAt : (st₀.frame.slots c.dst).toNat + c.dstOffset = copy.dst
  /-- the loop's slots are distinct -/
  distinct : c.temps.Nodup

/-- The state `st` of the loop started from `st₀`, after `i` iterations: the first `8 * i` bytes
are copied, the address slots and the counter have advanced `i` times, and no other slot has
changed. This is proof-only evidence. -/
structure CopyLoop.At {w : Nat} (copy : ByteCopy) (c : CopyLoop) (st₀ st : Flat.State w)
    (i : Nat) : Prop where
  /-- the first `8 * i` bytes are copied -/
  mem : st.mem = copy.after (8 * i)
  /-- the events are kept -/
  world : st.world = st₀.world
  /-- the cost is kept -/
  cost : st.cost = st₀.cost
  /-- the source address has advanced -/
  src : st.frame.slots c.src = BitVec.ofNat w ((st₀.frame.slots c.src).toNat + 8 * i)
  /-- the destination address has advanced -/
  dst : st.frame.slots c.dst = BitVec.ofNat w ((st₀.frame.slots c.dst).toNat + 8 * i)
  /-- the counter counts the iterations -/
  counter : st.frame.slots c.counter = BitVec.ofNat w i
  /-- no other slot has changed -/
  same : SameBut c.temps st₀.frame st.frame

theorem effectiveAddr_ofNat_mod {w base offset : Nat} :
    effectiveAddr (BitVec.ofNat w base) offset = (base + offset) % 2 ^ w := by
  simp [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- One iteration of the loop, while words are left: the test passes, the piece copies the next
word, and the addresses and the counter advance, so the body branches back by `br 0`. -/
theorem CopyLoop.iterate {copy : ByteCopy} {c : CopyLoop} {st₀ st : Flat.State w} {i : Nat}
    (ready : c.Ready copy st₀) (at_ : c.At copy st₀ st i) (left : i < c.words) :
    ∃ st', Ends ctx c.body st (.branch 0 st') ∧ c.At copy st₀ st' (i + 1) := by
  obtain ⟨bits, ok, inside, srcAt, dstAt, distinct⟩ := ready
  subst bits
  obtain ⟨mem, world, cost, src, dst, counter, same⟩ := at_
  simp only [CopyLoop.temps, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_or] at distinct
  obtain ⟨⟨tSrc, tDst, tCounter, tTest⟩, ⟨srcDst, srcCounter, srcTest⟩, ⟨dstCounter, dstTest⟩,
    counterTest, -⟩ := distinct
  have fits := ok.srcFits
  have dstFits := ok.dstFits
  have wordsFit : c.words < 2 ^ 64 := by omega
  -- the test passes
  let st₁ : Flat.State 64 := { st with frame := st.frame.set c.test 1 }
  have tested : Reaches ctx (.bin c.test .ult (.slot c.counter) (.imm c.words)) st st₁ := by
    have := Reaches.bin (ctx := ctx) st c.test .ult (.slot c.counter) (.imm c.words)
    simp only [Flat.BinOp.eval, Flat.Operand.eval, counter, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans left wordsFit), Nat.mod_eq_of_lt wordsFit, left,
      ↓reduceIte] at this
    exact this
  have passed : Reaches ctx (.ite (.slot c.test) .skip (.br 1)) st₁ st₁ :=
    Reaches.ite_true (by simp [st₁, Flat.Operand.eval]) (Reaches.skip st₁)
  -- the piece copies the next word
  obtain ⟨word, copied⟩ := Piece.reaches (ctx := ctx) (copy := copy) (st := st₁)
    (p := ⟨c.temp, c.src, c.srcOffset, c.dst, c.dstOffset, 8 * i, .w8⟩)
    { bits := rfl, ok, inside := by simp [Flat.Width.bytes]; omega
      mem := mem
      srcAddr := by
        simp only [st₁, Frame.set_slots, srcTest, ite_false, src, effectiveAddr_ofNat_mod]
        rw [Nat.add_right_comm, srcAt, Nat.mod_eq_of_lt (by omega)]
      dstAddr := by
        simp only [st₁, Frame.set_slots, dstTest, ite_false, dst, effectiveAddr_ofNat_mod]
        rw [Nat.add_right_comm, dstAt, Nat.mod_eq_of_lt (by omega)]
      apart := Ne.symm tDst }
  -- the addresses and the counter advance, and the body branches back
  refine ⟨_, Ends.seqs_cons tested (Ends.seqs_cons passed (Ends.seqs_cons copied
    (Ends.seqs_cons (Reaches.bin _ _ _ _ _) (Ends.seqs_cons (Reaches.bin _ _ _ _ _)
      (Ends.seqs_cons (Reaches.bin _ _ _ _ _) (Ends.br _ 0)))))), ?_⟩
  refine ⟨by simp [Flat.Width.bytes, Nat.mul_add], world, cost, ?_, ?_, ?_, ?_⟩
  · simp only [st₁, Frame.set_slots, srcTest, srcCounter, srcDst, Ne.symm tSrc, src, ite_false,
      Flat.Operand.eval, Flat.BinOp.eval, BitVec.ofNat_add_ofNat]
    congr 1
  · simp only [st₁, Frame.set_slots, dstTest, dstCounter, Ne.symm srcDst, Ne.symm tDst, dst,
      ite_false, Flat.Operand.eval, Flat.BinOp.eval, BitVec.ofNat_add_ofNat]
    congr 1
  · simp only [st₁, Frame.set_slots, counterTest, Ne.symm tCounter, Ne.symm srcCounter,
      Ne.symm dstCounter, counter, ite_false, ite_true, Flat.Operand.eval, Flat.BinOp.eval,
      BitVec.ofNat_add_ofNat]
  · exact ((((same.set (by simp [CopyLoop.temps]) _).set (by simp [CopyLoop.temps]) _).set
      (by simp [CopyLoop.temps]) _).set (by simp [CopyLoop.temps]) _).set
      (by simp [CopyLoop.temps]) _

/-- The loop copies its words: from a state where it has made no iteration, it falls through to
one where it has made them all. The body runs `Ends.loop`'s induction, with `CopyLoop.iterate`
for each iteration, and leaves by `br 1` once the test fails. -/
theorem CopyLoop.reaches {copy : ByteCopy} {c : CopyLoop} {st₀ st : Flat.State w}
    (ready : c.Ready copy st₀) (start : c.At copy st₀ st 0) :
    ∃ st', Reaches ctx (.block (.loop c.body)) st st' ∧ c.At copy st₀ st' c.words := by
  have bits := ready.bits
  subst bits
  have wordsFit : c.words < 2 ^ 64 := by have := ready.ok.srcFits; have := ready.inside; omega
  obtain ⟨out, ends, st', rfl, at_⟩ := Ends.loop (ctx := ctx) (body := c.body)
    (fun i st' => c.At copy st₀ st' i)
    (fun out => ∃ st', out = .branch 1 st' ∧ c.At copy st₀ st' c.words) c.words
    (fun i st' le at_ => by
      rcases Nat.lt_or_eq_of_le le with lt | rfl
      · exact .inl ⟨lt, CopyLoop.iterate ready at_ lt⟩
      · -- the test fails and the body leaves by `br 1`
        have distinct := ready.distinct
        simp only [CopyLoop.temps, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, not_or] at distinct
        obtain ⟨-, ⟨-, -, srcTest⟩, ⟨-, dstTest⟩, counterTest, -⟩ := distinct
        let st₁ : Flat.State 64 := { st' with frame := st'.frame.set c.test 0 }
        have tested : Reaches ctx (.bin c.test .ult (.slot c.counter) (.imm c.words)) st' st₁ := by
          have := Reaches.bin (ctx := ctx) st' c.test .ult (.slot c.counter) (.imm c.words)
          simp only [Flat.BinOp.eval, Flat.Operand.eval, at_.counter, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt wordsFit, Nat.lt_irrefl, ↓reduceIte] at this
          exact this
        refine .inr ⟨.branch 1 st₁, Ends.seqs_cons tested (Ends.seqs_stop
          (Ends.ite_false (by simp [st₁, Flat.Operand.eval]) (Ends.br st₁ 1)) (by simp)),
          by simp, st₁, rfl, { at_ with
            src := by simp only [st₁, Frame.set_slots, srcTest, ite_false]; exact at_.src
            dst := by simp only [st₁, Frame.set_slots, dstTest, ite_false]; exact at_.dst
            counter := by simp only [st₁, Frame.set_slots, counterTest, ite_false]; exact at_.counter
            same := at_.same.set (by simp [CopyLoop.temps]) _ }⟩)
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

/-- What `copyBytes` needs of the state it runs from: its address slots were allocated before
it and hold the copy's addresses, and the copy is one that can be made from the state's memory.
This is proof-only evidence. -/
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
before it. A short run is a run of pieces, `PiecesRun.reaches`; a long one copies its 8-byte
words in `CopyLoop.reaches` and then the bytes left as pieces. -/
theorem copyBytes_reaches {alloc after : Alloc} {slots : CopySlots} {copy : ByteCopy}
    {code : Flat.Stmt}
    (lowered : copyBytes copy.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
      .ok (code, after))
    {st : Flat.State w} (ready : slots.Ready alloc st copy) :
    ∃ st', Reaches ctx code st st' ∧
      OnlyFresh alloc { st with mem := copy.after copy.size } st' := by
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
    have fits := ok.srcFits
    have dstFits := ok.dstFits
    let N := alloc.nextSlot
    let c : CopyLoop := ⟨N, N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset, N + 1 + 1 + 1,
      N + 1 + 1 + 1 + 1, copy.size / 8⟩
    -- the addresses go to the loop's slots, and the counter starts at zero
    let frame₂ : Flat.Frame 64 := (st.frame.set (N + 1) (st.frame.slots slots.src)).set
      (N + 1 + 1) (st.frame.slots slots.dst)
    let st₂ : Flat.State 64 := { st with frame := frame₂ }
    let st₃ : Flat.State 64 := { st₂ with frame := st₂.frame.set (N + 1 + 1 + 1) 0 }
    have srcN : slots.src ≠ N + 1 := by omega
    have dstN : slots.dst ≠ N + 1 := by omega
    have dstN' : slots.dst ≠ N + 1 + 1 := by omega
    have moved : Reaches ctx (seqs [.mov (N + 1) (.slot slots.src),
        .mov (N + 1 + 1) (.slot slots.dst)]) st st₂ := by
      let frame₁ : Flat.Frame 64 := st.frame.set (N + 1) (st.frame.slots slots.src)
      have second := Reaches.mov (ctx := ctx) { st with frame := frame₁ } (N + 1 + 1)
        (.slot slots.dst)
      simp only [frame₁, Flat.Operand.eval, Frame.set_slots, dstN, ite_false] at second
      exact Reaches.seqs_cons (Reaches.mov st _ _) second
    have s₂ : st₂.frame.slots (N + 1) = st.frame.slots slots.src := by simp [st₂, frame₂]
    have d₂ : st₂.frame.slots (N + 1 + 1) = st.frame.slots slots.dst := by simp [st₂, frame₂]
    have ready : c.Ready copy st₂ :=
      ⟨rfl, ok, Nat.mul_div_le _ _, by rw [s₂]; exact srcAt, by rw [d₂]; exact dstAt, by
        simp [c, CopyLoop.temps]; omega⟩
    have start : c.At copy st₂ st₃ 0 :=
      { mem := by simp [st₃, st₂, mem, ByteCopy.after_zero]
        world := rfl, cost := rfl
        src := by apply BitVec.eq_of_toNat_eq; simp [st₃, c]
        dst := by apply BitVec.eq_of_toNat_eq; simp [st₃, c]
        counter := by simp [st₃, c]
        same := (SameBut.refl _ _).set (by simp [c, CopyLoop.temps]) _ }
    obtain ⟨st₄, looped, at_⟩ := CopyLoop.reaches (ctx := ctx) ready start
    have counted : Reaches ctx (seqs [.mov (N + 1 + 1 + 1) (.imm 0),
        .block (.loop c.body)]) st₂ st₄ :=
      Reaches.seqs_cons (Reaches.mov st₂ _ _) looped
    have head := Reaches.seqs_append (ys := [_]) moved counted
    -- what the loop leaves below the first free slot
    have kept : ∀ n, n < N → st₄.frame.slots n = st.frame.slots n := by
      intro n lt
      rw [at_.same.2 n (by simp [c, CopyLoop.temps]; omega)]
      have ne₁ : n ≠ N + 1 := by omega
      have ne₂ : n ≠ N + 1 + 1 := by omega
      simp [st₂, frame₂, ne₁, ne₂]
    have whole : 8 * (copy.size / 8) + copy.size % 8 = copy.size := Nat.div_add_mod _ _
    have words : c.words = copy.size / 8 := rfl
    have src₄ := at_.src
    have dst₄ := at_.dst
    have mem₄ := at_.mem
    rw [words] at src₄ dst₄ mem₄
    by_cases tailZero : copy.size % 8 = 0
    · -- no bytes are left over
      refine ⟨st₄, ?_, ⟨kept, by rw [at_.same.1]; rfl, ?_, at_.world, at_.cost⟩⟩
      · rw [tailZero]
        exact Reaches.seqs_append head (Reaches.skip st₄)
      · rw [mem₄]; congr 1; omega
    · -- the bytes left over are copied piece by piece
      have s₄ : (st₄.frame.slots (N + 1)).toNat + slots.srcOffset =
          copy.src + 8 * (copy.size / 8) := by
        rw [src₄, s₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have d₄ : (st₄.frame.slots (N + 1 + 1)).toNat + slots.dstOffset =
          copy.dst + 8 * (copy.size / 8) := by
        rw [dst₄, d₂, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨frame', tail, same⟩ := PiecesRun.reaches (ctx := ctx) (copy := copy)
        (r := ⟨N, N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset, 8 * (copy.size / 8),
          copy.size % 8⟩) (st := st₄)
        ⟨rfl, ok, by dsimp only; omega, mem₄, s₄, d₄, by dsimp only; omega, by dsimp only; omega⟩
      refine ⟨_, Reaches.seqs_append head tail, ⟨fun n lt => ?_, ?_, ?_, at_.world, at_.cost⟩⟩
      · rw [same.2 n (by simp; omega)]; exact kept n lt
      · rw [same.1, at_.same.1]; rfl
      · dsimp only; rw [whole]

end Millipede.Lower.Sim
