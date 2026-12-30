module

public import Millipede.Compile.LowerSimFresh

/-!
# Straight-line code over bytes

`bytesToWord_reaches` shows that `bytesToWord` leaves the little-endian number of a run of bytes
in its slot, and `copyBytes_reaches` that `copyBytes` writes the source's bytes over the
destination, piece by piece or in a Flat loop over its words, each changing nothing else but
temporaries. Both rest on `Reaches`, some run of a statement that falls through. Each iteration
of a loop over words charges one unit of cost, so a run of `copyBytes` or `zeroBytes` ends at a
state that `OnlyFresh` describes but for its cost, which is higher by the iterations the
allocation state counted.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Runs that fall through -/

/-- Some run of the Flat statement `code` from `st` falls through to `st'`. -/
@[expose]
public def Reaches {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st st' : Flat.State w) : Prop :=
  ∃ fuel, Flat.exec ctx fuel code st = .normal st'

variable {w : Nat} {ctx : Flat.Ctx w} {st st' mid : Flat.State w} {out : Flat.Outcome w}
  {a b s : Flat.Stmt}

/-- Composes two sequential `Reaches` steps into one `Reaches` over `.seq`. -/
public theorem Reaches.seq (first : Reaches ctx a st mid) (second : Reaches ctx b mid st') :
    Reaches ctx (.seq a b) st st' :=
  let ⟨f₁, e₁⟩ := first;
  let ⟨f₂, e₂⟩ := second;
  ⟨_, exec_seq_normal ⟨⟨ctx, a, st⟩, b, f₁, f₂, mid, .normal st'⟩ e₁ e₂ (by simp)⟩

/-- Executing `skip` reaches the same Flat state in one step. -/
public theorem Reaches.skip (st : Flat.State w) : Reaches ctx .skip st st :=
  ⟨1, rfl⟩

/-- A run from a state with `d` more cost reaches the state with `d` more cost. -/
public theorem Reaches.addCost (h : Reaches ctx a st st') (d : Nat) :
    Reaches ctx a { st with cost := st.cost + d } { st' with cost := st'.cost + d } :=
  let ⟨fuel, e⟩ := h
  ⟨fuel, by
    rw [exec_addCost, e]
    rfl⟩

/-- A run that reaches a state with cost `c + d` reaches it as the state with cost `c`, charged
`d` more. -/
private theorem Reaches.reset {c d : Nat} (h : Reaches ctx a st st') (cost : st'.cost = c + d) :
    Reaches ctx a st { ({ st' with cost := c } : Flat.State w) with cost := c + d } := by
  cases st'
  simp only at cost
  subst cost
  exact h

/-- Reaching `st'` via `skip` implies `st' = st`. -/
public theorem Reaches.skip_inv : Reaches ctx .skip st st' → st' = st
  | ⟨_ + 1, h⟩ => by
    simp only [Flat.exec, Flat.execSimple] at h
    cases h
    rfl

/-- Prepends a statement `s` to a `Reaches` derivation over `seqs ss`. -/
public theorem Reaches.seqs_cons {ss : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Reaches ctx (seqs ss) mid st') : Reaches ctx (seqs (s :: ss)) st st' := by
  cases ss <;>
    first
    | exact first.seq rest
    | ( rw [rest.skip_inv]
        exact first)

/-- Some run of the Flat statement `code` from `st` ends with `out`, which is not running out of
fuel. -/
@[expose]
public def Ends {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st : Flat.State w)
    (out : Flat.Outcome w) : Prop :=
  out ≠ .outOfFuel ∧ ∃ fuel, Flat.exec ctx fuel code st = out

/-- Reaching `st'` normally is a special case of `Ends` with `.normal st'`. -/
public theorem Reaches.ends {code : Flat.Stmt} {st st' : Flat.State w}
    (h : Reaches ctx code st st') : Ends ctx code st (.normal st') :=
  ⟨by simp, h⟩

/-- Composes a normal `Reaches` prefix with an `Ends` suffix in a `.seq`. -/
public theorem Ends.seq_normal (first : Reaches ctx a st mid) (second : Ends ctx b mid out) :
    Ends ctx (.seq a b) st out :=
  let ⟨f₁, e₁⟩ := first
  let ⟨fueled, f₂, e₂⟩ := second
  ⟨fueled, _, exec_seq_normal ⟨⟨ctx, a, st⟩, b, f₁, f₂, mid, out⟩ e₁ e₂ fueled⟩

/-- Prepends a normal `Reaches` step to an `Ends` derivation over a nonempty `seqs`. -/
public theorem Ends.seqs_cons {s y : Flat.Stmt} {ys : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Ends ctx (seqs (y :: ys)) mid out) : Ends ctx (seqs (s :: y :: ys)) st out :=
  Ends.seq_normal first rest

/-- When the first statement of `seqs` exits abnormally, the sequence ends with that outcome. -/
public theorem Ends.seqs_stop {ys : List Flat.Stmt} (first : Ends ctx s st out)
    (stops : ∀ mid, out ≠ .normal mid) : Ends ctx (seqs (s :: ys)) st out := by
  cases ys with
  | nil => exact first
  | cons y ys' =>
    let ⟨fueled, f, e⟩ := first
    exact ⟨fueled, _, exec_seq_stop ⟨⟨ctx, s, st⟩, seqs (y :: ys'), f, out⟩ e stops⟩

/-- Executing `br depth` ends immediately with `.branch depth st`. -/
public theorem Ends.br (st : Flat.State w) (depth : Nat) :
    Ends ctx (.br depth) st (.branch depth st) :=
  ⟨by simp, 1, rfl⟩

/-- When the condition of `ite` evaluates to zero, the `ite` ends as its else branch does. -/
public theorem Ends.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Ends ctx b st out) : Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h
  ⟨fueled, fuel + 1, by simpa only [Flat.exec, zero, ↓reduceIte]⟩

/-- When the condition of `ite` is nonzero, the `ite` reaches what its then branch reaches. -/
public theorem Reaches.ite_true {cond : Flat.Operand} (nonzero : cond.eval st.frame ≠ 0)
    (h : Reaches ctx a st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by
    simp only [Flat.exec, nonzero, ↓reduceIte]
    exact e⟩

/-- When the condition of `ite` is zero, the `ite` reaches what its else branch reaches. -/
public theorem Reaches.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Reaches ctx b st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by
    simp only [Flat.exec, zero, ↓reduceIte]
    exact e⟩

/-- Composes a normal `Reaches` prefix over `seqs xs` with an `Ends` suffix over nonempty `seqs ys`. -/
public theorem Ends.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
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
      · next _ hne => exact False.elim (hne mid h)

/-- Composes two normal `Reaches` derivations over concatenated `seqs` lists. -/
public theorem Reaches.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Reaches ctx (seqs ys) mid st') : Reaches ctx (seqs (xs ++ ys)) st st' := by
  cases ys with
  | nil =>
    rw [(second : Reaches ctx .skip mid st').skip_inv, List.append_nil]
    exact first
  | cons => exact (Ends.seqs_append first second.ends (by simp)).2

/-- Executing `tick n` increments the Flat state cost by `n`. -/
public theorem Reaches.tick (st : Flat.State w) (n : Nat) :
    Reaches ctx (.tick n) st { st with cost := st.cost + n } :=
  ⟨1, rfl⟩

/-- Executing `mov` updates the destination slot with the evaluated source operand. -/
public theorem Reaches.mov (st : Flat.State w) (dst : Nat) (src : Flat.Operand) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst (src.eval st.frame) } :=
  ⟨1, rfl⟩

/-- Executing `bin` stores the evaluated binary operation result in the destination slot. -/
public theorem Reaches.bin (st : Flat.State w) (dst : Nat) (op : Flat.BinOp)
    (lhs rhs : Flat.Operand) :
    Reaches ctx (.bin dst op lhs rhs) st
      { st with frame := st.frame.set dst (op.eval (lhs.eval st.frame) (rhs.eval st.frame)) } :=
  ⟨1, rfl⟩

/-- Executing `frameAddr` writes `dataAddr + offset` into the destination slot. -/
public theorem Reaches.frameAddr (st : Flat.State w) (dst offset : Nat) :
    Reaches ctx (.frameAddr dst offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.frame.dataAddr + offset)) } :=
  ⟨1, rfl⟩

/-- Executing `load` from a readable address writes the loaded little-endian word to `dst`. -/
public theorem Reaches.load {dst : Nat} {width : Flat.Width} {base : Flat.Operand}
    {offset addr : Nat} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (readable : st.mem.readable addr width.bytes = true) :
    Reaches ctx (.load dst width base offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.mem.readNat addr width.bytes)) } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, loadWord, at_, readable]⟩

/-- Executing `store` to a writable address writes the source operand bytes into memory. -/
public theorem Reaches.store {width : Flat.Width} {base : Flat.Operand} {offset addr : Nat}
    {src : Flat.Operand} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (writable : st.mem.writable addr width.bytes = true) :
    Reaches ctx (.store width base offset src) st
      { st with mem := st.mem.writeNat addr width.bytes (src.eval st.frame).toNat } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, storeWord, at_, writable]⟩

/-! ## Pieces of a run of bytes -/

/-- The pieces `ps` cover the bytes from offset `start` to offset `stop` in order, each piece
starting where the one before it ends. -/
private def Tiles : List (Nat × Flat.Width) → Nat → Nat → Prop
  | [], start, stop => start = stop
  | (o, width) :: ps, start, stop => o = start ∧ Tiles ps (start + width.bytes) stop

/-- Appending two contiguous tilings produces a tiling of the combined span. -/
private theorem Tiles.append :
    ∀ {xs ys : List (Nat × Flat.Width)} {a b c : Nat},
      Tiles xs a b → Tiles ys b c → Tiles (xs ++ ys) a c
  | [], _, _, _, _, h₁, h₂ => by
    simp only [Tiles] at h₁
    subst h₁
    exact h₂
  | (o, width) :: xs, _, _, _, _, ⟨ho, h₁⟩, h₂ => ⟨ho, Tiles.append h₁ h₂⟩

/-- A sequence of `n` consecutive word-width pieces tiles `[0, wordBytes * n)`. -/
private theorem Tiles.words (wordBytes : Nat) (hw : wordBytes = 4 ∨ wordBytes = 8) :
    ∀ n : Nat,
      Tiles
        ((List.range n).map fun i => (wordBytes * i, if wordBytes = 8 then Flat.Width.w8 else .w4))
        0 (wordBytes * n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    exact
      (Tiles.words wordBytes hw n).append
        ⟨rfl, by rcases hw with rfl | rfl <;> simp [Flat.Width.bytes, Tiles] <;> omega⟩

/-- The pieces of a run of `size` bytes cover it in order. -/
private theorem pieces_tiles (wordBytes size : Nat) (hw : wordBytes = 4 ∨ wordBytes = 8) :
    Tiles (pieces wordBytes size) 0 size := by
  rcases hw with rfl | rfl
  · unfold pieces
    dsimp only
    simp only [show (4 = 8) = False from by decide, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true, List.append_nil]
    refine
      Tiles.append (b := 4 * (size / 4) + (if 2 ≤ size % 4 then 2 else 0))
        (Tiles.append (Tiles.words 4 (Or.inl rfl) _) ?_) ?_
    all_goals (repeat' split) <;> simp [Tiles, Flat.Width.bytes] <;> omega
  · unfold pieces
    dsimp only
    simp only [↓reduceIte, decide_true, Bool.true_and]
    refine
      Tiles.append (b :=
        8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0) + (if 2 ≤ size % 4 then 2 else 0))
        (Tiles.append (b := 8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0))
          (Tiles.append (Tiles.words 8 (Or.inr rfl) (size / 8)) ?_) ?_)
        ?_
    all_goals
      by_cases h4 : 4 ≤ size % 8 <;> by_cases h2 : 2 ≤ size % 4 <;> by_cases h1 : size % 2 = 1 <;>
        simp [h4, h2, h1, Tiles, Flat.Width.bytes] <;>
        omega

/-- Each piece of a covering starts at or after the covering's start and ends at or before its
stop. -/
private theorem Tiles.le :
    ∀ {ps : List (Nat × Flat.Width)} {start stop : Nat}, Tiles ps start stop → start ≤ stop
  | [], _, _, h => Nat.le_of_eq h
  | (_, _) :: _, _, _, ⟨_, h⟩ => Nat.le_trans (Nat.le_add_right _ _) (Tiles.le h)

/-- Every piece of `pieces` is at most a word wide. -/
private theorem pieces_small (wordBytes size : Nat) (hw : wordBytes = 4 ∨ wordBytes = 8) :
    ∀ p ∈ pieces wordBytes size, p.2.bytes ≤ wordBytes := by
  intro ⟨o, width⟩ hmem
  rcases hw with rfl | rfl <;> unfold pieces at hmem <;> dsimp only at hmem
  · simp only [show (4 = 8) = False from by decide, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true, List.append_nil, List.mem_append, List.mem_map, List.mem_range,
      List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;> simp [Flat.Width.bytes]
  · simp only [↓reduceIte, decide_true, Bool.true_and, List.mem_append, List.mem_map,
      List.mem_range, List.mem_ite_nil_right, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with (((⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) <;>
      simp [Flat.Width.bytes]

/-- Running the code `f` of each piece of a covering in turn ends with `P stop` when the code of
each piece takes `P` from the piece's offset to its end. -/
private theorem Reaches.tiles (f : Nat × Flat.Width → List Flat.Stmt)
    (P : Nat → Flat.State w → Prop) {wordBytes stop : Nat}
    (step :
      ∀ o width mid,
        width.bytes ≤ wordBytes →
          o + width.bytes ≤ stop →
          P o mid → ∃ st', Reaches ctx (seqs (f (o, width))) mid st' ∧ P (o + width.bytes) st') :
    ∀ {ps : List (Nat × Flat.Width)} {start : Nat} {st : Flat.State w},
      (∀ p ∈ ps, p.2.bytes ≤ wordBytes) →
        Tiles ps start stop →
        P start st → ∃ st', Reaches ctx (seqs (ps.flatMap f)) st st' ∧ P stop st'
  | [], _, st, _, h, hp => by
    subst h
    exact ⟨st, .skip st, hp⟩
  | (o, width) :: ps, _, _, small, ⟨rfl, h⟩, hp => by
    obtain ⟨mid, first, hmid⟩ := step o width _ (small (o, width) (by simp)) (Tiles.le h) hp
    obtain ⟨st', rest, hst'⟩ := Reaches.tiles f P step (fun p hp => small p (by simp [hp])) h hmid
    refine ⟨st', ?_, hst'⟩
    rw [List.flatMap_cons]
    exact first.seqs_append rest

/-- A per-piece code generator and progress invariant for `Reaches.pieces`. This is a mix of data
and proof specification. -/
public structure PieceLoop (w : Nat) where
  /-- the Flat statements generated for one `(offset, width)` piece -/
  body : Nat × Flat.Width → List Flat.Stmt
  /-- the invariant holding after the first `count` bytes have been processed -/
  inv : Nat → Flat.State w → Prop

/-- Running the code `loop.body` of each piece of a run of `size` bytes in turn ends with
`loop.inv size` when each piece advances `loop.inv` across its width. -/
public theorem Reaches.pieces (loop : PieceLoop w) {wordBytes size : Nat}
    (hw : wordBytes = 4 ∨ wordBytes = 8)
    (step :
      ∀ o width mid,
        width.bytes ≤ wordBytes →
          o + width.bytes ≤ size →
          loop.inv o mid →
          ∃ st', Reaches ctx (seqs (loop.body (o, width))) mid st' ∧ loop.inv (o + width.bytes) st')
    (start : loop.inv 0 st) :
    ∃ st',
      Reaches ctx (seqs ((pieces wordBytes size).flatMap loop.body)) st st' ∧ loop.inv size st' :=
  Reaches.tiles loop.body loop.inv step (pieces_small wordBytes size hw)
    (pieces_tiles wordBytes size hw) start

/-! ## Bytes and numbers -/

/-- Reading `count` bytes yields a list of length `count`. -/
public theorem readBytes_length (mem : Memory) (addr count : Nat) :
    (mem.readBytes addr count).length = count := by
  simp only [Memory.readBytes, List.length_map, List.length_range]

/-- Reading `m + n` bytes splits into the first `m` bytes followed by `n` bytes at `addr + m`. -/
public theorem readBytes_add (mem : Memory) (addr m n : Nat) :
    mem.readBytes addr (m + n) = mem.readBytes addr m ++ mem.readBytes (addr + m) n := by
  simp only [Memory.readBytes, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

/-- Little-endian decoding of appended byte lists shifts the second list by `256 ^ xs.length`. -/
private theorem bytesToNat_append (xs ys : List UInt8) :
    Layout.bytesToNat (xs ++ ys) =
      Layout.bytesToNat xs + 256 ^ xs.length * Layout.bytesToNat ys := by
  induction xs with
  | nil => simp [Layout.bytesToNat]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, Layout.bytesToNat, ih, Nat.pow_succ, Nat.mul_add,
      Nat.mul_left_comm 256, Nat.mul_assoc, Nat.add_assoc]

/-- Little-endian decoding of `xs` is strictly below `256 ^ xs.length`. -/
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

/-- Every Flat memory access width covers at least one byte. -/
public theorem Width.bytes_pos (width : Flat.Width) : 0 < width.bytes := by cases width <;> decide

/-- Any sub-range inside a readable memory range is also readable. -/
public theorem readable_within {mem : Memory} {addr count : Nat}
    (h : mem.readable addr count = true) {start len : Nat} (inside : start + len ≤ count) :
    mem.readable (addr + start) len = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

/-- Any sub-range inside a writable memory range is also writable. -/
public theorem writable_within {mem : Memory} {addr count : Nat}
    (h : mem.writable addr count = true) {start len : Nat} (inside : start + len ≤ count) :
    mem.writable (addr + start) len = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

/-- The address `offset` bytes past a word that holds `base` is `base + offset` when that does not
wrap. -/
public theorem effectiveAddr_ofNat {w base offset : Nat} (fits : base + offset < 2 ^ w)
    {word : Word w} (h : word.toNat = base) : effectiveAddr word offset = base + offset := by
  simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt fits]

/-- Reading slot `m` after updating slot `n` returns `v` when `m = n` and the prior value otherwise. -/
@[simp]
public theorem Frame.set_slots {w : Nat} (frame : Flat.Frame w) (n m : Nat) (v : Word w) :
    (frame.set n v).slots m = if m = n then v else frame.slots m :=
  rfl

/-- Updating a frame slot leaves `dataAddr` unchanged. -/
@[simp]
public theorem Frame.set_dataAddr {w : Nat} (frame : Flat.Frame w) (n : Nat) (v : Word w) :
    (frame.set n v).dataAddr = frame.dataAddr :=
  rfl

/-! ## Reading a number -/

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

/-- Inputs for one piece step of `bytesToWord_reaches`. This is data. -/
private structure WordReadStepData (w : Nat) where
  /-- the allocation state -/
  alloc : Alloc
  /-- the starting state before `bytesToWord` -/
  st : Flat.State w
  /-- the current state before this piece -/
  mid : Flat.State w
  /-- total bytes being read -/
  size : Nat
  /-- base address slot -/
  src : Nat
  /-- base byte offset -/
  offset : Nat
  /-- destination slot -/
  dst : Nat
  /-- byte offset of this piece -/
  pieceOff : Nat
  /-- access width of this piece -/
  width : Flat.Width

/-- Proof preconditions for one piece step of `bytesToWord_reaches`. This is proof-only
evidence. -/
private structure WordReadStepReq {w : Nat} (d : WordReadStepData w) : Prop where
  /-- the whole `bytesToWord` call is well-formed -/
  ok : WordReadOk d.alloc d.st d.size d.src d.offset d.dst
  /-- this piece lies inside `d.size` -/
  inside : d.pieceOff + d.width.bytes ≤ d.size
  /-- the accumulator holds the first `d.pieceOff` bytes -/
  fresh :
    OnlyFresh d.alloc
      { d.st with
        frame :=
          d.st.frame.set d.dst
            (BitVec.ofNat w
              (Layout.bytesToNat
                (d.st.mem.readBytes ((d.st.frame.slots d.src).toNat + d.offset) d.pieceOff))) }
      d.mid

/-- One piece of `bytesToWord` loads `d.width.bytes` bytes and ors them into `d.dst`. -/
private theorem bytesToWord_step {d : WordReadStepData w} (req : WordReadStepReq d) :
    ∃ st',
      Reaches ctx
          (seqs
            [.load d.alloc.nextSlot d.width (.slot d.src) (d.offset + d.pieceOff),
              .bin d.alloc.nextSlot .shl (.slot d.alloc.nextSlot) (.imm (8 * d.pieceOff)),
              .bin d.dst .bor (.slot d.dst) (.slot d.alloc.nextSlot)])
          d.mid st' ∧
        OnlyFresh d.alloc
          { d.st with
            frame :=
              d.st.frame.set d.dst
                (BitVec.ofNat w
                  (Layout.bytesToNat
                    (d.st.mem.readBytes ((d.st.frame.slots d.src).toNat + d.offset)
                      (d.pieceOff + d.width.bytes)))) }
          st' := by
  have ok := req.ok
  have inside := req.inside
  have fresh := req.fresh
  have bits := ok.bits
  have srcLt := ok.srcBelow
  have dstLt := ok.dstBelow
  have apart := ok.apart
  have small := ok.small
  have fits := ok.fits
  have readable := ok.readable
  have widthPos := Width.bytes_pos d.width
  let base := (d.st.frame.slots d.src).toNat + d.offset
  have target :
    d.mid.frame.slots d.dst =
      BitVec.ofNat w (Layout.bytesToNat (d.st.mem.readBytes base d.pieceOff)) := by
    simpa [base] using fresh.slots d.dst dstLt
  have loaded :=
    Reaches.load (ctx := ctx) (st := d.mid) (dst := d.alloc.nextSlot) (width := d.width) (base :=
      .slot d.src) (offset := d.offset + d.pieceOff) (addr := base + d.pieceOff)
      (by
        rw [Nat.add_assoc, Flat.Operand.eval, fresh.slots d.src srcLt]
        exact effectiveAddr_ofNat (by omega) (by simp [Ne.symm apart]))
      (by
        rw [fresh.mem]
        exact readable_within readable (by omega))
  have hShifted :=
    Reaches.bin (ctx := ctx)
      { d.mid with
        frame :=
          d.mid.frame.set d.alloc.nextSlot
            (BitVec.ofNat w (d.mid.mem.readNat (base + d.pieceOff) d.width.bytes)) }
      d.alloc.nextSlot .shl (.slot d.alloc.nextSlot) (.imm (8 * d.pieceOff))
  refine
    ⟨_,
      Reaches.seqs_cons loaded
        (Reaches.seqs_cons hShifted
          (Reaches.bin (ctx := ctx) _ d.dst .bor (.slot d.dst) (.slot d.alloc.nextSlot))),
      { fresh with slots := fun n lt => ?_ }⟩
  have hFreshN := fresh.slots n lt
  by_cases hn : n = d.dst
  · subst hn
    have hsh : 8 * d.pieceOff % 2 ^ w % w = 8 * d.pieceOff := by
      rcases bits with rfl | rfl <;> omega
    simpa only [base, Flat.Operand.eval, Flat.BinOp.eval, Frame.set_slots,
      show d.dst ≠ d.alloc.nextSlot by omega, ↓reduceIte, target, fresh.mem, readNat_eq_bytesToNat,
      BitVec.toNat_ofNat, hsh] using orPiece bits d.st.mem base d.pieceOff d.width.bytes (by omega)
  · simp only [Frame.set_slots, show n ≠ d.alloc.nextSlot by omega, ite_false, hn, hFreshN]

/-- `bytesToWord` leaves the little-endian number of the bytes it reads in its target slot and
changes no other slot allocated before it: each piece's bytes are or-ed in above the rest. -/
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
  simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨t, a₁, hStep⟩ := lowered
  have ht : t = alloc.nextSlot := hStep.1.1
  have hCode := hStep.2.1
  subst ht hCode
  let loop : PieceLoop w :=
    { body := fun (o, width) =>
        [.load alloc.nextSlot width (.slot src) (offset + o),
          .bin alloc.nextSlot .shl (.slot alloc.nextSlot) (.imm (8 * o)),
          .bin dst .bor (.slot dst) (.slot alloc.nextSlot)]
      inv := fun c st' =>
        OnlyFresh alloc
          { st with
            frame :=
              st.frame.set dst
                (BitVec.ofNat w
                  (Layout.bytesToNat (st.mem.readBytes ((st.frame.slots src).toNat + offset) c))) }
          st' }
  obtain ⟨st', run, done⟩ :=
    Reaches.pieces (ctx := ctx) loop (wordBytes := w / 8) (size := size) wb
      (fun o width mid _ inside fresh =>
        bytesToWord_step (ctx := ctx) (d := ⟨alloc, st, mid, size, src, offset, dst, o, width⟩)
          ⟨ok, inside, fresh⟩)
      (st := { st with frame := st.frame.set dst (BitVec.ofNat w 0) })
      (by
        simpa only [loop, Memory.readBytes, Layout.bytesToNat, List.range_zero, List.map_nil] using
          OnlyFresh.refl _ _)
  exact ⟨st', Reaches.seqs_cons (Reaches.mov st dst (.imm 0)) run, done⟩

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

/-- How a `block` ends when its body ends with `out`. -/
@[expose]
public def blockExit : Flat.Outcome w → Flat.Outcome w
  | .branch 0 st => .normal st
  | .branch (d + 1) st => .branch d st
  | out => out

/-- How a `loop` ends when its body ends with `out`, which is not `br 0`. -/
@[expose]
public def loopExit : Flat.Outcome w → Flat.Outcome w
  | .branch (d + 1) st => .branch d st
  | out => out

/-- Wrapping a statement that ends with `out` in a `block` ends with `blockExit out`. -/
public theorem Ends.block {body : Flat.Stmt} (h : Ends ctx body st out) :
    Ends ctx (.block body) st (blockExit out) := by
  obtain ⟨fueled, fuel, e⟩ := h
  cases out with
  | outOfFuel => exact absurd rfl fueled
  | branch d _ =>
    cases d <;>
      exact
        ⟨by simp only [blockExit, ne_eq, reduceCtorEq, not_false_eq_true], fuel + 1, by
          simp only [blockExit, Flat.exec, e]⟩
  | _ =>
    exact
      ⟨by simp only [blockExit, ne_eq, reduceCtorEq, not_false_eq_true], fuel + 1, by
        simp only [blockExit, Flat.exec, e]⟩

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

/-- Writing an empty byte list leaves memory unchanged. -/
public theorem writeBytes_nil (mem : Memory) (addr : Nat) : mem.writeBytes addr [] = mem := by
  cases mem
  simp only [Memory.writeBytes, List.length_nil]
  congr
  funext a
  simp
  omega

/-- Writing `xs` at `addr` followed by `ys` at `addr + xs.length` writes `xs ++ ys` at `addr`. -/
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

/-- Reading a range disjoint from a byte write returns the original bytes. -/
public theorem readBytes_writeBytes_apart (mem : Memory) {addr count at_ : Nat} (data : List UInt8)
    (apart : addr + count ≤ at_ ∨ at_ + data.length ≤ addr) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, Memory.writeBytes]
  exact
    List.map_congr_left fun i mem => by
      simp at mem
      simp only [show ¬(at_ ≤ addr + i ∧ addr + i < at_ + data.length) from by omega, ↓reduceIte]

/-- Writing bytes preserves memory readability. -/
@[simp]
public theorem readable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).readable addr count = mem.readable addr count :=
  rfl

/-- Writing bytes preserves memory writability. -/
@[simp]
public theorem writable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8)
    (addr count : Nat) : (mem.writeBytes at_ data).writable addr count = mem.writable addr count :=
  rfl

/-! ## Byte overlays and memory-span separation -/

/-- Bytes `L` with `b` written over them starting at byte offset `off`. -/
@[expose]
public def Bytes.overlay (L : List UInt8) (off : Nat) (b : List UInt8) : List UInt8 :=
  L.take off ++ b ++ L.drop (off + b.length)

/-- Overlaying `b` inside `L` preserves the total byte length. -/
public theorem Bytes.overlay_length {L b : List UInt8} {off : Nat}
    (fits : off + b.length ≤ L.length) : (Bytes.overlay L off b).length = L.length := by
  simp only [Bytes.overlay, List.length_append, List.length_take, List.length_drop]
  omega

/-- Overlaying an empty byte list leaves `L` unchanged. -/
@[simp]
public theorem Bytes.overlay_nil (L : List UInt8) (off : Nat) : Bytes.overlay L off [] = L := by
  simp [Bytes.overlay]

/-- Bytes zero over `[lo, hi)` stay zero there when bytes are overlaid before `lo`. -/
public theorem Bytes.overlay_zero {L b : List UInt8} {off lo hi : Nat}
    (zero : ∀ i (h : i < L.length), lo ≤ i → i < hi → L[i] = 0) (before : off + b.length ≤ lo) :
    ∀ i (h : i < (Bytes.overlay L off b).length),
      lo ≤ i → i < hi → (Bytes.overlay L off b)[i] = 0 := by
  intro i h lo' hi'
  simp only [Bytes.overlay, List.getElem_append, List.getElem_take, List.getElem_drop,
    List.length_append, List.length_take, List.length_drop] at h ⊢
  repeat' split
  all_goals
    first
    | omega
    | (apply zero <;> omega)

/-- A slice of bytes that are all zero over `[a, a + k)` equals `Layout.zeros k`. -/
private theorem take_drop_zeros {L : List UInt8} {a k : Nat} (fit : a + k ≤ L.length)
    (zero : ∀ i (h : i < L.length), a ≤ i → i < a + k → L[i] = 0) :
    (L.drop a).take k = Layout.zeros k :=
  List.ext_getElem
    (by
      simp [Layout.zeros]
      omega)
    fun i h₁ h₂ => by
    have hK : i < k := by
      simp [Layout.zeros] at h₂
      omega
    simp only [List.getElem_take, List.getElem_drop, Layout.zeros, List.getElem_replicate]
    exact zero (a + i) (by omega) (by omega) (by omega)

/-- Two runs of bytes overlaid over zero bytes, the second after the first, leave them with the
zeros between. -/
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
`Bytes.overlay outer off inner` at `addr`. -/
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
    rw [List.getElem?_append_left
        (by
          simp [hl]
          omega),
      List.getElem?_append_right (by omega), hl, show a - addr - off = a - (addr + off) by omega]
  · simp only [hi, ↓reduceIte]
    split
    · simp only [Bytes.overlay, List.getD_eq_getElem?_getD]
      by_cases lt : a - addr < off
      · rw [List.getElem?_append_left
            (by
              simp [hl]
              omega),
          List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
      · rw [List.getElem?_append_right
            (by
              simp [hl]
              omega),
          List.getElem?_drop]
        congr 2
        simp only [List.length_append, hl]
        omega
    · rfl

/-- Sub-span of `span` starting `off` bytes into `span` with length `len`. -/
@[expose]
public def Span.subspan (span : Span) (off len : Nat) : Span :=
  ⟨span.addr + off, len, span.exclusive⟩

/-- A sub-span contained in a span disjoint from `other` is also disjoint from `other`. -/
public theorem Span.disjoint_of_subspan {span other : Span} {off len : Nat}
    (inside : off + len ≤ span.len) (apart : span.disjoint other = true) :
    (Span.subspan span off len).disjoint other = true := by
  simp only [Span.subspan, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at apart ⊢
  grind

/-- Memory `after` keeps the regions of `before` and changes at most bytes inside `span`. This is
proof-only evidence. -/
public structure Memory.WritesOnly (span : Span) (before after : Memory) : Prop where
  /-- memory regions are unchanged -/
  regions : after.regions = before.regions
  /-- every byte outside `span` keeps its prior value -/
  outside : ∀ a, span.contains a = false → after.bytes a = before.bytes a

/-- Writing `data` at `addr` modifies only the span `⟨addr, data.length, true⟩`. -/
public theorem Memory.WritesOnly.writeBytes (mem : Memory) (addr : Nat) (data : List UInt8) :
    Memory.WritesOnly ⟨addr, data.length, true⟩ mem (mem.writeBytes addr data)
    where
  regions := rfl
  outside a h := by
    simp only [Span.contains, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [Memory.writeBytes, show ¬(addr ≤ a ∧ a < addr + data.length) by omega, ↓reduceIte]

/-- A `Memory.WritesOnly` update preserves every byte of any span disjoint from `span`. -/
public theorem Memory.WritesOnly.eq_of_disjoint {span other : Span} {m₀ m₁ : Memory}
    (writes : Memory.WritesOnly span m₀ m₁) (apart : other.disjoint span = true) {a : Nat}
    (ha : other.contains a = true) : m₁.bytes a = m₀.bytes a := by
  apply writes.outside a
  simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.and_eq_true, Bool.and_eq_false_iff, decide_eq_false_iff_not] at apart ha ⊢
  omega

/-- Reading bytes inside a span disjoint from a `Memory.WritesOnly` footprint returns the prior
bytes. -/
public theorem Memory.WritesOnly.readBytes_disjoint {span : Span} {m₀ m₁ : Memory}
    (writes : Memory.WritesOnly span m₀ m₁) {addr count : Nat}
    (apart : Span.disjoint ⟨addr, count, true⟩ span = true) :
    m₁.readBytes addr count = m₀.readBytes addr count := by
  simp only [Memory.readBytes]
  refine List.map_congr_left fun i hi => writes.eq_of_disjoint apart ?_
  have hLt := List.mem_range.1 hi
  simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Reading bytes from a span disjoint from `writeBytes` returns the original bytes. -/
public theorem Memory.readBytes_writeBytes_disjoint {mem : Memory} {addr count at_ : Nat}
    {data : List UInt8}
    (apart : Span.disjoint ⟨addr, count, true⟩ ⟨at_, data.length, true⟩ = true) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count :=
  (Memory.WritesOnly.writeBytes mem at_ data).readBytes_disjoint apart

/-- Encoding the little-endian integer decoded from `bytes` recovers `bytes`. -/
public theorem natBytes_bytesToNat :
    ∀ bytes : List UInt8, Memory.natBytes (Layout.bytesToNat bytes) bytes.length = bytes
  | [] => rfl
  | b :: bs => by
    have : b.toNat < 256 := b.toNat_lt_size
    simp [Memory.natBytes_succ, Layout.bytesToNat, natBytes_bytesToNat bs,
      show (b.toNat + 256 * Layout.bytesToNat bs) / 256 = Layout.bytesToNat bs by omega]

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

/-- What a copy needs: both runs end below `2 ^ 64`, the source is readable, the destination is
writable, and they share no byte or are the same run. This is proof-only evidence. -/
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

/-- Copying zero bytes leaves memory unchanged. -/
private theorem ByteCopy.after_zero (copy : ByteCopy) : copy.after 0 = copy.mem := by
  simp [ByteCopy.after, Memory.readBytes, writeBytes_nil]

/-- The frame `frame'` differs from `frame` at most in the slots `temps`. -/
public def SameBut (temps : List Nat) (frame frame' : Flat.Frame w) : Prop :=
  frame'.dataAddr = frame.dataAddr ∧ ∀ n, n ∉ temps → frame'.slots n = frame.slots n

/-- Every frame satisfies `SameBut` with itself. -/
public theorem SameBut.refl (temps : List Nat) (frame : Flat.Frame w) : SameBut temps frame frame :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Updating a slot listed in `temps` preserves `SameBut temps`. -/
public theorem SameBut.set {temps : List Nat} {frame frame' : Flat.Frame w}
    (h : SameBut temps frame frame') {n : Nat} (mem : n ∈ temps) (v : Word w) :
    SameBut temps frame (frame'.set n v) :=
  ⟨h.1, fun m out => by
    have hNe : m ≠ n := by
      intro eq
      subst eq
      exact out mem
    simp only [Frame.set_slots, hNe, ite_false, h.2 m out]⟩

/-- The slots and offsets `copyBytes` copies between: the source address is in slot `src` plus
`srcOffset`, and the destination address in slot `dst` plus `dstOffset`. This is data. -/
public structure CopySlots where
  /-- the slot of the source address -/
  src : Nat
  /-- the offset from it -/
  srcOffset : Nat
  /-- the slot of the destination address -/
  dst : Nat
  /-- the offset from it -/
  dstOffset : Nat

/-- The pieces of `count` bytes from offset `start` of a copy between the address slots plus
offsets of `CopySlots`, by way of slot `temp`. This is data. -/
public structure PiecesRun extends CopySlots where
  /-- the slot the bytes pass through -/
  temp : Nat
  /-- where the pieces start in the run -/
  start : Nat
  /-- the number of bytes they cover -/
  count : Nat

/-- What a run of pieces needs of the state it runs from: the word width, the bytes before it are
copied, and its address slots hold the run's addresses at its start. This is proof-only evidence. -/
public structure PiecesRun.Ready {w : Nat} (copy : ByteCopy) (r : PiecesRun) (st : Flat.State w) :
    Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the copy is one that can be made -/
  ok : copy.Ok w
  /-- the pieces lie inside the run -/
  inside : r.start + r.count ≤ copy.size
  /-- the bytes before them are copied -/
  mem : st.mem = copy.after r.start
  /-- the source address -/
  srcAt : 0 < r.count → (st.frame.slots r.src).toNat + r.srcOffset = copy.src + r.start
  /-- the destination address -/
  dstAt : 0 < r.count → (st.frame.slots r.dst).toNat + r.dstOffset = copy.dst + r.start
  /-- the source's address slot is not the temporary -/
  srcApart : r.src ≠ r.temp
  /-- the destination's address slot is not the temporary -/
  dstApart : r.dst ≠ r.temp

/-- State invariant maintained across pieces of `PiecesRun.reaches`. This is proof-only
evidence. -/
private structure PiecesInv {w : Nat} (copy : ByteCopy) (r : PiecesRun) (st mid : Flat.State w)
    (done : Nat) : Prop where
  /-- the first `r.start + done` bytes have been copied -/
  mem : mid.mem = copy.after (r.start + done)
  /-- the world is unchanged -/
  world : mid.world = st.world
  /-- the cost is unchanged -/
  cost : mid.cost = st.cost
  /-- only the temporary slot changed in the frame -/
  same : SameBut [r.temp] st.frame mid.frame

/-- Inputs for one load-store step of `PiecesRun.reaches`. This is data. -/
private structure PiecesStepData (w : Nat) where
  /-- the Flat context -/
  ctx : Flat.Ctx w
  /-- the byte copy being performed -/
  copy : ByteCopy
  /-- the pieces-run configuration -/
  run : PiecesRun
  /-- the state at the start of the pieces run -/
  st : Flat.State w
  /-- the intermediate state before this piece -/
  mid : Flat.State w
  /-- the byte offset of this piece within the run -/
  offset : Nat
  /-- the access width of this piece -/
  width : Flat.Width

/-- Proof preconditions for one load-store step of `PiecesRun.reaches`. This is proof-only
evidence. -/
private structure PiecesStepReq {w : Nat} (d : PiecesStepData w) : Prop where
  /-- the overall pieces run is ready at `d.st` -/
  ready : d.run.Ready d.copy d.st
  /-- the piece width is at most one machine word -/
  widthLe : d.width.bytes ≤ w / 8
  /-- the piece lies within `d.run.count` -/
  within : d.offset + d.width.bytes ≤ d.run.count
  /-- the loop invariant holds at `d.mid` after `d.offset` bytes -/
  inv : PiecesInv d.copy d.run d.st d.mid d.offset

/-- Memory update equality for one piece step of `PiecesRun.step`. -/
private theorem PiecesRun.step_mem {w : Nat} {d : PiecesStepData w} (req : PiecesStepReq d)
    (readSame :
      d.mid.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes =
        d.copy.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes) :
    d.mid.mem.writeNat (d.copy.dst + (d.run.start + d.offset)) d.width.bytes
        (BitVec.ofNat w
            (d.mid.mem.readNat (d.copy.src + (d.run.start + d.offset)) d.width.bytes)).toNat =
      d.copy.after (d.run.start + (d.offset + d.width.bytes)) := by
  have bits := req.ready.bits
  have widthLe := req.widthLe
  have pow : (256 : Nat) ^ d.width.bytes ≤ 2 ^ w := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by rcases bits with rfl | rfl <;> omega)
  have bytesLen := readBytes_length d.copy.mem (d.copy.src + (d.run.start + d.offset)) d.width.bytes
  have small :=
    bytesToNat_lt (d.copy.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes)
  simp only [BitVec.toNat_ofNat, readNat_eq_bytesToNat, readSame, bytesLen] at small ⊢
  have back :=
    natBytes_bytesToNat (d.copy.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes)
  have shift :=
    writeBytes_append d.copy.mem d.copy.dst
      (d.copy.mem.readBytes d.copy.src (d.run.start + d.offset))
      (d.copy.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes)
  rw [readBytes_length] at shift back
  rw [Nat.mod_eq_of_lt (by omega), Memory.writeNat, back, req.inv.mem, ByteCopy.after, shift, ←
    readBytes_add, ByteCopy.after, Nat.add_assoc]

/-- One load-store piece of `PiecesRun.reaches` copies `d.width.bytes` bytes at `d.offset`. -/
private theorem PiecesRun.step {w : Nat} {d : PiecesStepData w} (req : PiecesStepReq d) :
    ∃ st',
      Reaches d.ctx
          (seqs
            [.load d.run.temp d.width (.slot d.run.src) (d.run.srcOffset + d.offset),
              .store d.width (.slot d.run.dst) (d.run.dstOffset + d.offset) (.slot d.run.temp)])
          d.mid st' ∧
        PiecesInv d.copy d.run d.st st' (d.offset + d.width.bytes) := by
  have ready := req.ready
  have within := req.within
  have inv := req.inv
  have ok := ready.ok
  have inside := ready.inside
  have srcFits := ok.srcFits
  have dstFits := ok.dstFits
  have widthPos := Width.bytes_pos d.width
  have hSrcAt := ready.srcAt (by omega)
  have hDstAt := ready.dstAt (by omega)
  have readSame :
    d.mid.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes =
      d.copy.mem.readBytes (d.copy.src + (d.run.start + d.offset)) d.width.bytes := by
    rw [inv.mem, ByteCopy.after,
      readBytes_writeBytes_apart _ _
        (by
          rw [readBytes_length]
          rcases ok.apart with h | h | h <;> omega)]
  have loaded :=
    Reaches.load (ctx := d.ctx) (st := d.mid) (dst := d.run.temp) (width := d.width) (base :=
      .slot d.run.src) (offset := d.run.srcOffset + d.offset) (addr :=
      d.copy.src + (d.run.start + d.offset))
      (by
        rw [Flat.Operand.eval,
          inv.same.2 _ (by simp only [List.mem_singleton, ready.srcApart, not_false_eq_true])]
        exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by
        rw [inv.mem]
        simpa only [ByteCopy.after, readable_writeBytes, Nat.add_assoc] using
          readable_within ok.readable
            (show d.run.start + d.offset + d.width.bytes ≤ d.copy.size by omega))
  let word : Word w :=
    BitVec.ofNat w (d.mid.mem.readNat (d.copy.src + (d.run.start + d.offset)) d.width.bytes)
  have stored :=
    Reaches.store (ctx := d.ctx) (st := { d.mid with frame := d.mid.frame.set d.run.temp word })
      (width := d.width) (base := .slot d.run.dst) (src := .slot d.run.temp) (offset :=
      d.run.dstOffset + d.offset) (addr := d.copy.dst + (d.run.start + d.offset))
      (by
        simp only [Flat.Operand.eval, Frame.set_slots, ready.dstApart, ite_false,
          inv.same.2 _
              (by simp only [List.mem_singleton, ready.dstApart, not_false_eq_true] :
                d.run.dst ∉ [d.run.temp])]
        exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by
        rw [inv.mem]
        simpa only [ByteCopy.after, writable_writeBytes, Nat.add_assoc] using
          writable_within ok.writable
            (show d.run.start + d.offset + d.width.bytes ≤ d.copy.size by omega))
  refine
    ⟨_, Reaches.seqs_cons loaded stored,
      ⟨?_, inv.world, inv.cost, inv.same.set (by simp only [List.mem_singleton]) word⟩⟩
  simpa only [Flat.Operand.eval, Frame.set_slots, ite_true, word] using
    PiecesRun.step_mem req readSame

/-- A run of pieces copies its bytes and changes only its temporary slot. Each piece loads the
next bytes of the source, which the copy has not written, and stores them at the destination. -/
public theorem PiecesRun.reaches {w : Nat} {ctx : Flat.Ctx w} {copy : ByteCopy} {r : PiecesRun}
    {st : Flat.State w} (ready : r.Ready copy st) :
    ∃ frame',
      Reaches ctx
          (seqs
            ((pieces (w / 8) r.count).flatMap fun x =>
              [.load r.temp x.2 (.slot r.src) (r.srcOffset + x.1),
                .store x.2 (.slot r.dst) (r.dstOffset + x.1) (.slot r.temp)]))
          st
          { st with
            frame := frame', mem := copy.after (r.start + r.count) } ∧
        SameBut [r.temp] st.frame frame' := by
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases ready.bits with rfl | rfl <;> simp
  let loop : PieceLoop w :=
    { body := fun x =>
        [.load r.temp x.2 (.slot r.src) (r.srcOffset + x.1),
          .store x.2 (.slot r.dst) (r.dstOffset + x.1) (.slot r.temp)]
      inv := fun c st' => PiecesInv copy r st st' c }
  obtain ⟨st', run, hInv⟩ :=
    Reaches.pieces (ctx := ctx) loop (wordBytes := w / 8) (size := r.count) wb
      (fun o width mid widthLe within inv =>
        PiecesRun.step (d := ⟨ctx, copy, r, st, mid, o, width⟩) ⟨ready, widthLe, within, inv⟩)
      (st := st) ⟨by simp only [ready.mem, Nat.add_zero], rfl, rfl, SameBut.refl _ _⟩
  refine ⟨st'.frame, ?_, hInv.same⟩
  have hMem := hInv.mem
  have hWorld := hInv.world
  have hCost := hInv.cost
  cases st
  cases st'
  simp only at hMem hWorld hCost ⊢
  subst hWorld hCost
  rw [← hMem]
  exact run

/-! ## Loops over words -/

/-- Composes two `SameBut` relations when the second's modified slots are a subset of the first's. -/
private theorem SameBut.trans_sub {temps more : List Nat} {f g h : Flat.Frame w}
    (first : SameBut temps f g) (second : SameBut more g h) (sub : ∀ n ∈ more, n ∈ temps) :
    SameBut temps f h :=
  ⟨second.1.trans first.1, fun n out => (second.2 n fun m => out (sub n m)).trans (first.2 n out)⟩

/-- The code that advances each address slot of a list by `wordBytes`. -/
private def advance (wordBytes : Nat) (addrs : List Nat) : List Flat.Stmt :=
  addrs.map fun a => .bin a .add (.slot a) (.imm wordBytes)

/-- Outcome of running `advance wordBytes addrs` on `st`. This is proof-only evidence. -/
private structure AdvanceResult {w : Nat} (ctx : Flat.Ctx w) (wordBytes : Nat) (addrs : List Nat)
    (st : Flat.State w) (frame' : Flat.Frame w) : Prop where
  /-- the advance sequence reaches `frame'` -/
  reaches : Reaches ctx (seqs (advance wordBytes addrs)) st { st with frame := frame' }
  /-- only slots in `addrs` changed -/
  same : SameBut addrs st.frame frame'
  /-- each address slot increased by `wordBytes` -/
  advanced : ∀ a ∈ addrs, frame'.slots a = st.frame.slots a + BitVec.ofNat w wordBytes

/-- Advancing distinct address slots adds `wordBytes` to each and changes no other slot. -/
private theorem Reaches.advance {wordBytes : Nat} {addrs : List Nat} (nodup : addrs.Nodup)
    (st : Flat.State w) : ∃ frame', AdvanceResult ctx wordBytes addrs st frame' := by
  induction addrs generalizing st with
  | nil => exact ⟨st.frame, ⟨Reaches.skip st, SameBut.refl _ _, by simp⟩⟩
  | cons a rest ih =>
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.1 nodup
    have hStep := Reaches.bin (ctx := ctx) st a .add (.slot a) (.imm wordBytes)
    obtain ⟨frame', hRes⟩ := ih nodup _
    refine
      ⟨frame',
        ⟨Reaches.seqs_cons hStep hRes.reaches,
          ((SameBut.refl (a :: rest) _).set (by simp) _).trans_sub hRes.same
            (fun _ => List.mem_cons_of_mem _),
          fun b mem => ?_⟩⟩
    rcases List.mem_cons.1 mem with rfl | hMem
    · rw [hRes.same.2 _ notIn]
      simp [Flat.BinOp.eval, Flat.Operand.eval]
    · have hNe : b ≠ a := by
        intro eq
        subst eq
        exact notIn hMem
      rw [hRes.advanced _ hMem]
      simp [Frame.set_slots, hNe]

/-- The loop `wordLoop` writes: its word size, its counter and test slots, the address slots it
advances by `wordBytes` after each word, the code of one word, and the number of words. This is
data. -/
private structure WordLoop where
  /-- the number of bytes per word -/
  wordBytes : Nat
  /-- the slot of the iteration counter -/
  counter : Nat
  /-- the slot of the loop's test -/
  test : Nat
  /-- the address slots, advanced by `wordBytes` each iteration -/
  addrs : List Nat
  /-- the code of one word -/
  piece : Flat.Stmt
  /-- the number of words -/
  words : Nat

/-- The body of the loop, as `wordLoop` writes it. -/
private def WordLoop.body (c : WordLoop) : Flat.Stmt :=
  seqs
    ([.bin c.test .ult (.slot c.counter) (.imm c.words), .ite (.slot c.test) .skip (.br 1), .tick 1,
        c.piece] ++
      advance c.wordBytes c.addrs ++
      [.bin c.counter .add (.slot c.counter) (.imm 1), .br 0])

/-- The state `st` of a word loop started from `st₀` after `i` iterations, whose pieces leave
memory `memAt i` and change the slots `temps`. This is proof-only evidence. -/
private structure WordLoop.At {w : Nat} (c : WordLoop) (temps : List Nat) (memAt : Nat → Memory)
    (st₀ st : Flat.State w) (i : Nat) : Prop where
  /-- the pieces so far have written memory -/
  mem : st.mem = memAt i
  /-- the events are kept -/
  world : st.world = st₀.world
  /-- the addresses have advanced -/
  addrs :
    ∀ a ∈ c.addrs, st.frame.slots a = BitVec.ofNat w ((st₀.frame.slots a).toNat + c.wordBytes * i)
  /-- the counter counts the iterations -/
  counter : st.frame.slots c.counter = BitVec.ofNat w i
  /-- no other slot has changed -/
  same : SameBut (c.counter :: c.test :: c.addrs ++ temps) st₀.frame st.frame

/-- A word loop together with its temporary slots and per-iteration memory trajectory. This is
data. -/
private structure WordLoopSpec where
  /-- the loop parameters -/
  loop : WordLoop
  /-- temporary slots modified by each piece -/
  temps : List Nat
  /-- the memory state after `i` iterations -/
  memAt : Nat → Memory

/-- What a word loop needs: its word size fits, its slots are distinct, its count fits a word,
initial memory matches `memAt 0`, and each piece advances memory by one iteration while changing
only `temps`. This is proof-only evidence. -/
private structure WordLoop.Ready {w : Nat} (ctx : Flat.Ctx w) (spec : WordLoopSpec)
    (st₀ : Flat.State w) : Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the word size matches -/
  wb : spec.loop.wordBytes = w / 8
  /-- the number of words fits a word -/
  wordsFit : spec.loop.words < 2 ^ w
  /-- the loop's slots are distinct -/
  distinct : (spec.loop.counter :: spec.loop.test :: spec.loop.addrs ++ spec.temps).Nodup
  /-- starting memory matches iteration 0 -/
  memInit : st₀.mem = spec.memAt 0
  /-- a piece writes the next word -/
  piece :
    ∀ i st,
      i < spec.loop.words →
        spec.loop.At spec.temps spec.memAt st₀ st i →
        ∃ frame',
          Reaches ctx spec.loop.piece st
              { st with
                frame := frame', mem := spec.memAt (i + 1) } ∧
            SameBut spec.temps st.frame frame'

/-- Outcome of running a word loop from `st₀` to `st'`. This is proof-only evidence. -/
private structure WordLoopOutcome {w : Nat} (ctx : Flat.Ctx w) (spec : WordLoopSpec)
    (st₀ st' : Flat.State w) : Prop where
  /-- the loop code reaches `st'` -/
  reaches :
    Reaches ctx (seqs [.mov spec.loop.counter (.imm 0), .block (.loop spec.loop.body)]) st₀ st'
  /-- all `spec.loop.words` iterations have completed -/
  atEnd : spec.loop.At spec.temps spec.memAt st₀ st' spec.loop.words
  /-- one unit of cost was charged per iteration -/
  cost : st'.cost = st₀.cost + spec.loop.words

/-- Unpacked distinctness facts for the slots of a `WordLoopSpec`. This is proof-only evidence. -/
private structure LoopSlotsApart (spec : WordLoopSpec) : Prop where
  /-- counter and test slots differ -/
  counterTest : spec.loop.counter ≠ spec.loop.test
  /-- counter is not an address slot -/
  counterAddrs : spec.loop.counter ∉ spec.loop.addrs
  /-- counter is not a temporary slot -/
  counterTemps : spec.loop.counter ∉ spec.temps
  /-- test is not an address slot -/
  testAddrs : spec.loop.test ∉ spec.loop.addrs
  /-- address slots are distinct -/
  addrsNodup : spec.loop.addrs.Nodup
  /-- address and temporary slots are disjoint -/
  addrsTempsDisjoint : ∀ a ∈ spec.loop.addrs, a ∉ spec.temps

/-- Derives `LoopSlotsApart` from the nodup hypothesis on a word loop's slots. -/
private theorem LoopSlotsApart.of_nodup {spec : WordLoopSpec}
    (distinct : (spec.loop.counter :: spec.loop.test :: spec.loop.addrs ++ spec.temps).Nodup) :
    LoopSlotsApart spec := by
  rw [List.cons_append, List.cons_append] at distinct
  obtain ⟨hCtrNot, hTestNodup⟩ := List.nodup_cons.1 distinct
  obtain ⟨hTestNot, hAppendNodup⟩ := List.nodup_cons.1 hTestNodup
  obtain ⟨addrsNodup, _, hDisj⟩ := List.nodup_append.1 hAppendNodup
  simp only [List.mem_cons, List.mem_append, not_or] at hCtrNot hTestNot
  exact
    ⟨hCtrNot.1, hCtrNot.2.1, hCtrNot.2.2, hTestNot.1, addrsNodup, fun a ha ht =>
      hDisj a ha a ht rfl⟩

/-- Inputs for one iteration step of `WordLoop.reaches`. This is data. -/
private structure WordLoopStepCtx (w : Nat) where
  /-- the Flat context -/
  ctx : Flat.Ctx w
  /-- the word-loop specification -/
  spec : WordLoopSpec
  /-- the state at loop entry -/
  st₀ : Flat.State w
  /-- the state at the start of iteration `iter` -/
  st : Flat.State w
  /-- the current iteration index -/
  iter : Nat

/-- Continuation outcome for one word-loop iteration. This is proof-only evidence. -/
private structure WordLoopNext {w : Nat} (d : WordLoopStepCtx w) (st' : Flat.State w) : Prop where
  /-- the body branches back to the loop header -/
  ends : Ends d.ctx d.spec.loop.body d.st (.branch 0 st')
  /-- the loop invariant holds at `d.iter + 1` -/
  atNext : d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ st' (d.iter + 1)
  /-- cost increased by one unit -/
  cost : st'.cost = d.st₀.cost + (d.iter + 1)

/-- Exit outcome for one word-loop iteration. This is proof-only evidence. -/
private structure WordLoopExit {w : Nat} (d : WordLoopStepCtx w) (out : Flat.Outcome w) : Prop where
  /-- the body finishes with `out` -/
  ends : Ends d.ctx d.spec.loop.body d.st out
  /-- `out` is not a back-edge branch -/
  notBack : ∀ st', out ≠ .branch 0 st'
  /-- `out` exits the enclosing block with the final loop state -/
  exits :
    ∃ st',
      out = .branch 1 st' ∧
        d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ st' d.spec.loop.words ∧
        st'.cost = d.st₀.cost + d.spec.loop.words

/-- Proof preconditions for one iteration of `WordLoop`. This is proof-only evidence. -/
private structure WordLoopStepReq {w : Nat} (d : WordLoopStepCtx w) : Prop where
  /-- the word loop is ready from `d.st₀` -/
  ready : WordLoop.Ready d.ctx d.spec d.st₀
  /-- the iteration index has not passed `words` -/
  le : d.iter ≤ d.spec.loop.words
  /-- the loop invariant holds at `d.iter` -/
  atIter : d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ d.st d.iter
  /-- the current cost matches `d.iter` iterations -/
  cost : d.st.cost = d.st₀.cost + d.iter

/-- Frame progression across one active iteration of `WordLoop.step_continue`. This is data. -/
private structure LoopStepFrames (w : Nat) where
  /-- frame after setting the test slot to 1 -/
  afterTest : Flat.Frame w
  /-- frame after running the piece body -/
  afterPiece : Flat.Frame w
  /-- frame after advancing the address slots -/
  afterAdvance : Flat.Frame w

/-- Evidence for the three frames produced during one active iteration of `WordLoop`. Proof-only
evidence. -/
private structure LoopStepAdvanceReq {w : Nat} (d : WordLoopStepCtx w) (f : LoopStepFrames w) :
    Prop where
  /-- the loop's slots are pairwise distinct -/
  apart : LoopSlotsApart d.spec
  /-- loop invariant holds after setting the test slot -/
  atTest : d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ { d.st with frame := f.afterTest } d.iter
  /-- piece body preserves all slots outside `temps` -/
  samePiece : SameBut d.spec.temps f.afterTest f.afterPiece
  /-- advancing address slots reaches `f.afterAdvance` -/
  advRes :
    AdvanceResult d.ctx d.spec.loop.wordBytes d.spec.loop.addrs
      { d.st with
        frame := f.afterPiece, mem := d.spec.memAt (d.iter + 1), cost := d.st.cost + 1 }
      f.afterAdvance

/-- Re-establishes `WordLoop.At` after advancing addresses and incrementing the counter. -/
private theorem WordLoop.step_continue_at {w : Nat} {d : WordLoopStepCtx w} {f : LoopStepFrames w}
    (req : LoopStepAdvanceReq d f) :
    d.spec.loop.At d.spec.temps d.spec.memAt d.st₀
      { d.st with
        frame :=
          f.afterAdvance.set d.spec.loop.counter
            (Flat.BinOp.eval .add (Flat.Operand.eval f.afterAdvance (.slot d.spec.loop.counter))
              (Flat.Operand.eval f.afterAdvance (.imm 1)))
        mem := d.spec.memAt (d.iter + 1)
        cost := d.st.cost + 1 }
      (d.iter + 1) := by
  have apart := req.apart
  have at₁ := req.atTest
  have same₂ := req.samePiece
  have advRes := req.advRes
  refine ⟨rfl, at₁.world, fun a mem => ?_, ?_, ?_⟩
  · have hNe : a ≠ d.spec.loop.counter := by
      intro eq
      subst eq
      exact apart.counterAddrs mem
    simp only [Frame.set_slots, hNe, ite_false, advRes.advanced a mem]
    rw [same₂.2 a (apart.addrsTempsDisjoint a mem), at₁.addrs a mem, BitVec.ofNat_add_ofNat,
      Nat.mul_succ, Nat.add_assoc]
  · have hCtr : f.afterTest.slots d.spec.loop.counter = BitVec.ofNat w d.iter := at₁.counter
    simp only [Frame.set_slots, ite_true, Flat.BinOp.eval, Flat.Operand.eval,
      (advRes.same.2 _ apart.counterAddrs).trans (same₂.2 _ apart.counterTemps), hCtr,
      BitVec.ofNat_add_ofNat]
  · exact
      ((at₁.same.trans_sub same₂ fun _ h =>
                List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_append_right _ h))).trans_sub
            advRes.same fun _ h =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))).set
        (by simp) _

/-- Active iteration branch of `WordLoop.step` when `d.iter < d.spec.loop.words`. -/
private theorem WordLoop.step_continue {w : Nat} {d : WordLoopStepCtx w} (req : WordLoopStepReq d)
    (left : d.iter < d.spec.loop.words) : ∃ st', WordLoopNext d st' := by
  have apart := LoopSlotsApart.of_nodup req.ready.distinct
  have wordsFit := req.ready.wordsFit
  have at_ := req.atIter
  have cost := req.cost
  have ready := req.ready
  have hIterLt : d.iter < 2 ^ w := by omega
  let st₁ : Flat.State w := { d.st with frame := d.st.frame.set d.spec.loop.test 1 }
  have at₁ : d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ st₁ d.iter :=
    { at_ with
      addrs := fun a mem => by
        have hNe : a ≠ d.spec.loop.test := by
          intro eq
          subst eq
          exact apart.testAddrs mem
        simp only [st₁, Frame.set_slots, hNe, ite_false, at_.addrs a mem]
      counter := by simp [st₁, apart.counterTest, at_.counter]
      same := at_.same.set (by simp) _ }
  have tested :
    Reaches d.ctx (.bin d.spec.loop.test .ult (.slot d.spec.loop.counter) (.imm d.spec.loop.words))
      d.st st₁ := by
    simpa only [Flat.BinOp.eval, Flat.Operand.eval, at_.counter, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hIterLt, Nat.mod_eq_of_lt wordsFit, left, ↓reduceIte] using
      Reaches.bin (ctx := d.ctx) d.st d.spec.loop.test .ult (.slot d.spec.loop.counter)
        (.imm d.spec.loop.words)
  have passed :=
    Reaches.ite_true (ctx := d.ctx) (cond := .slot d.spec.loop.test) (b := .br 1)
      (by
        simp only [st₁, Flat.Operand.eval, Frame.set_slots, ↓reduceIte]
        intro h
        have h0 := congrArg BitVec.toNat h
        simp [Nat.mod_eq_of_lt
              (show 1 < 2 ^ w by rcases ready.bits with rfl | rfl <;> decide)] at h0)
      (Reaches.skip st₁)
  obtain ⟨frame₂, pieced, same₂⟩ :=
    ready.piece d.iter { st₁ with cost := st₁.cost + 1 } left
      ⟨at₁.mem, at₁.world, at₁.addrs, at₁.counter, at₁.same⟩
  obtain ⟨frame₃, advRes⟩ :=
    Reaches.advance (ctx := d.ctx) (wordBytes := d.spec.loop.wordBytes) apart.addrsNodup
      { st₁ with
        frame := frame₂, mem := d.spec.memAt (d.iter + 1), cost := st₁.cost + 1 }
  refine
    ⟨_,
      ⟨Ends.seqs_append
          (Reaches.seqs_append
            (Reaches.seqs_cons tested
              (Reaches.seqs_cons passed (Reaches.seqs_cons (Reaches.tick st₁ 1) pieced)))
            advRes.reaches)
          (Ends.seqs_cons
            (Reaches.bin (ctx := d.ctx) _ d.spec.loop.counter .add (.slot d.spec.loop.counter)
              (.imm 1))
            (Ends.br _ 0))
          (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]),
        WordLoop.step_continue_at (f := ⟨st₁.frame, frame₂, frame₃⟩) ⟨apart, at₁, same₂, advRes⟩, by
        simp only [st₁, cost, Nat.add_assoc]⟩⟩

/-- One iteration of a word loop's body either takes `br 0` to iteration `d.iter + 1` or exits by
`br 1` at `d.spec.loop.words`. -/
private theorem WordLoop.step {w : Nat} {d : WordLoopStepCtx w} (req : WordLoopStepReq d) :
    (d.iter < d.spec.loop.words ∧ ∃ st', WordLoopNext d st') ∨ ∃ out, WordLoopExit d out := by
  rcases Nat.lt_or_eq_of_le req.le with left | hEq
  · exact .inl ⟨left, WordLoop.step_continue req left⟩
  · have apart := LoopSlotsApart.of_nodup req.ready.distinct
    have wordsFit := req.ready.wordsFit
    have at_ : d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ d.st d.spec.loop.words := by
      rw [← hEq]
      exact req.atIter
    have cost : d.st.cost = d.st₀.cost + d.spec.loop.words := by
      rw [← hEq]
      exact req.cost
    let st₁ : Flat.State w := { d.st with frame := d.st.frame.set d.spec.loop.test 0 }
    have at₁ : d.spec.loop.At d.spec.temps d.spec.memAt d.st₀ st₁ d.spec.loop.words :=
      { at_ with
        addrs := fun a mem => by
          have hNe : a ≠ d.spec.loop.test := by
            intro eq
            subst eq
            exact apart.testAddrs mem
          simp only [st₁, Frame.set_slots, hNe, ite_false, at_.addrs a mem]
        counter := by simp [st₁, apart.counterTest, at_.counter]
        same := at_.same.set (by simp) _ }
    have tested :
      Reaches d.ctx
        (.bin d.spec.loop.test .ult (.slot d.spec.loop.counter) (.imm d.spec.loop.words)) d.st
        st₁ := by
      simpa only [Flat.BinOp.eval, Flat.Operand.eval, at_.counter, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt wordsFit, Nat.lt_irrefl, ↓reduceIte] using
        Reaches.bin (ctx := d.ctx) d.st d.spec.loop.test .ult (.slot d.spec.loop.counter)
          (.imm d.spec.loop.words)
    exact
      .inr
        ⟨.branch 1 st₁,
          ⟨Ends.seqs_cons tested
              (Ends.seqs_stop (Ends.ite_false (by simp [st₁, Flat.Operand.eval]) (Ends.br st₁ 1))
                (by simp)),
            by simp, st₁, rfl, at₁, cost⟩⟩

/-- A word loop from a state whose memory is `spec.memAt 0` runs its pieces: its counter starts
at zero, and while words are left the body charges one unit, runs one and branches back, and then
it leaves by `br 1`. -/
private theorem WordLoop.reaches {w : Nat} {ctx : Flat.Ctx w} {spec : WordLoopSpec}
    {st₀ : Flat.State w} (ready : WordLoop.Ready ctx spec st₀) :
    ∃ st', WordLoopOutcome ctx spec st₀ st' := by
  have apart := LoopSlotsApart.of_nodup ready.distinct
  let c := spec.loop
  let st : Flat.State w := { st₀ with frame := st₀.frame.set c.counter 0 }
  have hInit : c.At spec.temps spec.memAt st₀ st 0 ∧ st.cost = st₀.cost + 0 := by
    refine
      ⟨⟨ready.memInit, rfl, fun a h => ?_, by simp [st], (SameBut.refl _ _).set (by simp) _⟩, rfl⟩
    have hNe : a ≠ c.counter := by
      intro eq
      subst eq
      exact apart.counterAddrs h
    simp [st, hNe]
  obtain ⟨out, ends, hDone⟩ :=
    Ends.loop (ctx := ctx) (body := c.body)
      (fun i st' => c.At spec.temps spec.memAt st₀ st' i ∧ st'.cost = st₀.cost + i)
      (fun out =>
        ∃ st',
          out = .branch 1 st' ∧
            c.At spec.temps spec.memAt st₀ st' c.words ∧ st'.cost = st₀.cost + c.words)
      c.words
      (fun i st le hInv =>
        match WordLoop.step (d := ⟨ctx, spec, st₀, st, i⟩) ⟨ready, le, hInv.1, hInv.2⟩ with
        | .inl ⟨lt, st', hNext⟩ => .inl ⟨lt, st', hNext.ends, hNext.atNext, hNext.cost⟩
        | .inr ⟨out, hExit⟩ => .inr ⟨out, hExit.ends, hExit.notBack, hExit.exits⟩)
      0 st (Nat.zero_le _) hInit
  obtain ⟨st', hOutEq, hAtCost⟩ := hDone
  subst hOutEq
  exact
    ⟨st',
      ⟨Reaches.seqs_cons (Reaches.mov _ _ _) (ss := [_])
          (Ends.block ends : Ends ctx _ st (.normal st')).2,
        hAtCost.1, hAtCost.2⟩⟩

/-! ## `copyBytes` -/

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

/-- Inputs for copying one chunk inside the loop branch of `copyBytes_reaches`. This is data. -/
private structure CopyChunkData (w : Nat) where
  /-- the allocation state -/
  alloc : Alloc
  /-- the source and destination address slots -/
  slots : CopySlots
  /-- the full byte copy -/
  copy : ByteCopy
  /-- the state at the start of `copyBytes` -/
  st : Flat.State w
  /-- the state at the start of this chunk -/
  st' : Flat.State w
  /-- the number of words already copied -/
  wordIdx : Nat
  /-- the number of bytes in this chunk -/
  count : Nat

/-- Preconditions for copying one chunk inside `copyBytes_loop_reaches`. This is proof-only
evidence. -/
private structure CopyChunkReq {w : Nat} (d : CopyChunkData w) : Prop where
  /-- the full copy is ready at `d.st` -/
  ready : d.slots.Ready d.alloc d.st d.copy
  /-- the first `w / 8 * d.wordIdx` bytes are copied -/
  mem : d.st'.mem = d.copy.after (w / 8 * d.wordIdx)
  /-- this chunk fits inside `d.copy.size` -/
  within : w / 8 * d.wordIdx + d.count ≤ d.copy.size
  /-- the working source slot holds the advanced source address -/
  srcSlot :
    d.st'.frame.slots (d.alloc.nextSlot + 1) =
      BitVec.ofNat w ((d.st.frame.slots d.slots.src).toNat + w / 8 * d.wordIdx)
  /-- the working destination slot holds the advanced destination address -/
  dstSlot :
    d.st'.frame.slots (d.alloc.nextSlot + 1 + 1) =
      BitVec.ofNat w ((d.st.frame.slots d.slots.dst).toNat + w / 8 * d.wordIdx)

/-- Copies `d.count` bytes starting at word index `d.wordIdx` using the loop's working address
slots. -/
private theorem copyBytes_chunk_reaches {d : CopyChunkData w} (req : CopyChunkReq d) :
    ∃ frame',
      Reaches ctx
          (seqs
            ((pieces (w / 8) d.count).flatMap fun x =>
              [.load d.alloc.nextSlot x.2 (.slot (d.alloc.nextSlot + 1)) (d.slots.srcOffset + x.1),
                .store x.2 (.slot (d.alloc.nextSlot + 1 + 1)) (d.slots.dstOffset + x.1)
                  (.slot d.alloc.nextSlot)]))
          d.st'
          { d.st' with
            frame := frame', mem := d.copy.after (w / 8 * d.wordIdx + d.count) } ∧
        SameBut [d.alloc.nextSlot] d.st'.frame frame' := by
  have srcFits := req.ready.ok.srcFits
  have dstFits := req.ready.ok.dstFits
  have srcAt := req.ready.srcAt
  have dstAt := req.ready.dstAt
  have within := req.within
  refine
    PiecesRun.reaches (r :=
      ⟨⟨d.alloc.nextSlot + 1, d.slots.srcOffset, d.alloc.nextSlot + 1 + 1, d.slots.dstOffset⟩,
        d.alloc.nextSlot, w / 8 * d.wordIdx, d.count⟩)
      ⟨req.ready.bits, req.ready.ok, within, req.mem, fun hPos => ?_, fun hPos => ?_, ?_, ?_⟩
  · dsimp at hPos ⊢
    rw [req.srcSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · dsimp at hPos ⊢
    rw [req.dstSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · dsimp
    omega
  · dsimp
    omega

/-- Specification of the word-copying loop emitted by `copyBytes` when `copy.size` is large. -/
private def copyLoopSpec (w : Nat) (alloc : Alloc) (slots : CopySlots) (copy : ByteCopy) :
    WordLoopSpec :=
  let N := alloc.nextSlot
  { loop :=
      ⟨w / 8, N + 1 + 1 + 1, N + 1 + 1 + 1 + 1, [N + 1, N + 1 + 1],
        seqs
          [.load N (if w / 8 = 8 then .w8 else .w4) (.slot (N + 1)) slots.srcOffset,
            .store (if w / 8 = 8 then .w8 else .w4) (.slot (N + 1 + 1)) slots.dstOffset (.slot N)],
        copy.size / (w / 8)⟩
    temps := [N]
    memAt := fun i => copy.after (w / 8 * i) }

/-- Establishes `WordLoop.Ready` for the word loop inside `copyBytes_loop_reaches`. -/
private theorem copyBytes_loop_ready {alloc : Alloc} {slots : CopySlots} {copy : ByteCopy}
    (ready : CopySlots.Ready alloc st slots copy) :
    WordLoop.Ready ctx (copyLoopSpec w alloc slots copy)
      { st with
        frame :=
          (st.frame.set (alloc.nextSlot + 1) (st.frame.slots slots.src)).set
            (alloc.nextSlot + 1 + 1) (st.frame.slots slots.dst) } := by
  have bits := ready.bits
  have srcFits := ready.ok.srcFits
  refine
    ⟨bits, rfl, show copy.size / (w / 8) < 2 ^ w by rcases bits with rfl | rfl <;> omega, ?_, by
      simp [copyLoopSpec, ready.mem, ByteCopy.after_zero], fun i s lt at_ => ?_⟩
  · simp [copyLoopSpec]
    omega
  · change i < copy.size / (w / 8) at lt
    have hmul : w / 8 * i + w / 8 ≤ copy.size := by
      rcases bits with rfl | rfl <;> simp at lt <;> omega
    obtain ⟨frame', copied, same⟩ :=
      copyBytes_chunk_reaches (ctx := ctx) (d := ⟨alloc, slots, copy, st, s, i, w / 8⟩)
        ⟨ready, at_.mem, hmul, by
          simpa [copyLoopSpec] using at_.addrs (alloc.nextSlot + 1) (by simp [copyLoopSpec]), by
          simpa [copyLoopSpec] using at_.addrs (alloc.nextSlot + 1 + 1) (by simp [copyLoopSpec])⟩
    refine ⟨frame', ?_, same⟩
    rcases bits with rfl | rfl <;> simpa [copyLoopSpec, pieces, Nat.mul_add] using copied

/-- Loop branch of `copyBytes_reaches` when `copy.size` exceeds `unrollLimit`. -/
private theorem copyBytes_loop_reaches {alloc after : Alloc} {slots : CopySlots} {copy : ByteCopy}
    {code : Flat.Stmt} (ready : slots.Ready alloc st copy)
    (lowered :
      ¬copy.size ≤ unrollLimit ∧
        copyBytes (w / 8) copy.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
          .ok (code, after)) :
    ∃ st' charged, CopyBytesOutcome ctx alloc after copy code st st' charged := by
  have bits := ready.bits
  have srcBelow := ready.srcBelow
  have dstBelow := ready.dstBelow
  have haccess : accessOf (w / 8) = pure (if w / 8 = 8 then Flat.Width.w8 else .w4) := by
    rcases bits with rfl | rfl <;> rfl
  have hLow := lowered.2
  simp only [copyBytes, lowered.1, ↓reduceIte, haccess, M.bind_ok, freshSlot_ok, wordLoop,
    addWork_ok, M.pure_ok, and_assoc, exists_and_left, exists_eq_left, exists_eq_left',
    exists_const] at hLow
  obtain ⟨rfl, rfl⟩ := hLow
  have moved :
    Reaches ctx
      (seqs
        [.mov (alloc.nextSlot + 1) (.slot slots.src),
          .mov (alloc.nextSlot + 1 + 1) (.slot slots.dst)])
      st
      { st with
        frame :=
          (st.frame.set (alloc.nextSlot + 1) (st.frame.slots slots.src)).set
            (alloc.nextSlot + 1 + 1) (st.frame.slots slots.dst) } := by
    simpa [Flat.Operand.eval, show slots.dst ≠ alloc.nextSlot + 1 by omega] using
      (Reaches.mov (ctx := ctx) st (alloc.nextSlot + 1) (.slot slots.src)).seqs_cons (ss :=
        [.mov (alloc.nextSlot + 1 + 1) (.slot slots.dst)]) (Reaches.mov _ _ _)
  obtain ⟨st₄, loopOut⟩ := WordLoop.reaches (copyBytes_loop_ready (ctx := ctx) ready)
  obtain ⟨frame', tail, same⟩ :=
    copyBytes_chunk_reaches (ctx := ctx) (d :=
      ⟨alloc, slots, copy, st, st₄, copy.size / (w / 8), copy.size % (w / 8)⟩)
      ⟨ready, loopOut.atEnd.mem, by
        rw [Nat.div_add_mod]
        exact Nat.le_refl _, by
        simpa [copyLoopSpec] using
          loopOut.atEnd.addrs (alloc.nextSlot + 1) (by simp [copyLoopSpec]),
        by
        simpa [copyLoopSpec] using
          loopOut.atEnd.addrs (alloc.nextSlot + 1 + 1) (by simp [copyLoopSpec])⟩
  have reach :=
    (Reaches.seqs_append (Reaches.seqs_append (ys := [_]) moved loopOut.reaches) tail).reset (c :=
      st.cost) (d := copy.size / (w / 8)) (by simpa only [copyLoopSpec] using loopOut.cost)
  rw [Nat.div_add_mod] at reach
  refine
    ⟨{ st₄ with
        frame := frame', mem := copy.after copy.size, cost := st.cost },
      copy.size / (w / 8), by simp only [Nat.le_refl], reach,
      ⟨fun n lt => ?_, ?_, ?_, loopOut.atEnd.world, rfl⟩⟩
  · have hNotN : n ∉ [alloc.nextSlot] := by
      simp only [List.mem_singleton]
      omega
    have hNotLoop :
      n ∉
        (copyLoopSpec w alloc slots copy).loop.counter ::
            (copyLoopSpec w alloc slots copy).loop.test ::
            (copyLoopSpec w alloc slots copy).loop.addrs ++
          (copyLoopSpec w alloc slots copy).temps := by
      simp [copyLoopSpec]
      omega
    rw [same.2 n hNotN, loopOut.atEnd.same.2 n hNotLoop]
    simp only [Frame.set_slots, show n ≠ alloc.nextSlot + 1 by omega,
      show n ≠ alloc.nextSlot + 1 + 1 by omega, ite_false]
  all_goals simp only [same.1, loopOut.atEnd.same.1, Frame.set_dataAddr]

/-- `copyBytes` writes the source's bytes over the destination and changes no slot allocated
before it, copying a long run's words in a loop first. -/
public theorem copyBytes_reaches {alloc after : Alloc} {slots : CopySlots} {copy : ByteCopy}
    {code : Flat.Stmt}
    (lowered :
      copyBytes (w / 8) copy.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
        .ok (code, after))
    (ready : slots.Ready alloc st copy) :
    ∃ st' charged, CopyBytesOutcome ctx alloc after copy code st st' charged := by
  by_cases hSmall : copy.size ≤ unrollLimit
  · simp only [copyBytes, hSmall, ↓reduceIte, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t, a₁, hStep⟩ := lowered
    have ht : t = alloc.nextSlot := hStep.1.1
    have hCode := hStep.2.1
    have hAfter := hStep.2.2
    have ha₁ : a₁ = { alloc with nextSlot := alloc.nextSlot + 1 } := hStep.1.2
    subst ht hCode ha₁ hAfter
    obtain ⟨frame', run, same⟩ :=
      PiecesRun.reaches (ctx := ctx) (copy := copy) (r := ⟨slots, alloc.nextSlot, 0, copy.size⟩)
        (st := st)
        ⟨ready.bits, ready.ok, by simp, by simp [ready.mem, ByteCopy.after_zero], fun _ => by
          simpa using ready.srcAt, fun _ => by simpa using ready.dstAt, Nat.ne_of_lt ready.srcBelow,
          Nat.ne_of_lt ready.dstBelow⟩
    refine
      ⟨{ st with
          frame := frame', mem := copy.after (0 + copy.size) },
        0, by simp, run, ⟨fun n lt => ?_, same.1, by simp, rfl, rfl⟩⟩
    have hNotIn : n ∉ [alloc.nextSlot] := by
      simp
      omega
    simpa using same.2 n hNotIn
  · exact copyBytes_loop_reaches ready ⟨hSmall, lowered⟩

/-! ## `zeroBytes` -/

/-- Writing `m` zero bytes followed by `n` zero bytes writes `m + n` zero bytes. -/
private theorem writeBytes_zeros (mem : Memory) (addr m n : Nat) :
    (mem.writeBytes addr (Layout.zeros m)).writeBytes (addr + m) (Layout.zeros n) =
      mem.writeBytes addr (Layout.zeros (m + n)) := by
  simpa [Layout.zeros, List.replicate_append_replicate] using
    writeBytes_append mem addr (Layout.zeros m) (Layout.zeros n)

/-- Target address, slot, offset, and length for `zeroPieces_reaches`. This is data. -/
private structure ZeroTarget where
  /-- the slot holding the base address -/
  base : Nat
  /-- the byte offset from the base slot -/
  off : Nat
  /-- the number of bytes to zero -/
  count : Nat
  /-- the resolved destination byte address -/
  addr : Nat

/-- Preconditions for zeroing a contiguous run of bytes piece by piece. This is proof-only
evidence. -/
private structure ZeroPiecesReady {w : Nat} (st : Flat.State w) (target : ZeroTarget) : Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- when non-empty, the slot plus offset equals `target.addr` -/
  atAddr : 0 < target.count → (st.frame.slots target.base).toNat + target.off = target.addr
  /-- when non-empty, the zeroed run ends at or below `2 ^ w` -/
  fits : 0 < target.count → target.addr + target.count ≤ 2 ^ w
  /-- the run is writable -/
  writable : st.mem.writable target.addr target.count = true

/-- The stores of zeros over the pieces of a run of `target.count` bytes write zeros over the
run. -/
private theorem zeroPieces_reaches {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w}
    {target : ZeroTarget} (ready : ZeroPiecesReady st target) :
    Reaches ctx
      (seqs
        ((pieces (w / 8) target.count).map fun x =>
          .store x.2 (.slot target.base) (target.off + x.1) (.imm 0)))
      st { st with mem := st.mem.writeBytes target.addr (Layout.zeros target.count) } := by
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases ready.bits with rfl | rfl <;> simp
  have zero : ∀ width : Flat.Width, Memory.natBytes 0 width.bytes = Layout.zeros width.bytes :=
    fun width => by cases width <;> decide
  let loop : PieceLoop w :=
    { body := fun x => [Flat.Stmt.store x.2 (.slot target.base) (target.off + x.1) (.imm 0)]
      inv := fun c st' => st' = { st with mem := st.mem.writeBytes target.addr (Layout.zeros c) } }
  obtain ⟨st', run, rfl⟩ :=
    Reaches.pieces (ctx := ctx) loop (wordBytes := w / 8) (size := target.count) wb
      (fun o width mid _ inside h => by
        dsimp only [loop] at h
        have hPos := Width.bytes_pos width
        have hFits := ready.fits (by omega)
        have hAt := ready.atAddr (by omega)
        have hMidBase :
          (mid.frame.slots target.base).toNat = (st.frame.slots target.base).toNat := by rw [h]
        refine
          ⟨_,
            Reaches.store (ctx := ctx) (width := width) (base := .slot target.base) (offset :=
              target.off + o) (src := .imm 0) (addr := target.addr + o) (st := mid)
              (effectiveAddr_ofNat (w := w) (base := (st.frame.slots target.base).toNat) (offset :=
                  target.off + o) (by omega) hMidBase |>.trans
                (by omega))
              (by
                rw [h]
                simpa using
                  writable_within ready.writable (show o + width.bytes ≤ target.count by omega)),
            by
            simp only [loop, h, Flat.Operand.eval, BitVec.toNat_ofNat, Nat.zero_mod,
              Memory.writeNat, zero, writeBytes_zeros]⟩)
      (st := st) (by simp [loop, Layout.zeros, writeBytes_nil])
  rw [List.map_eq_flatMap]
  exact run

/-- What `zeroBytes` needs of the state it runs from: the address slot was allocated before,
and the run does not wrap and may be written. This is proof-only evidence. -/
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

/-- Inputs for zeroing one chunk inside `zeroBytes_loop_reaches`. This is data. -/
private structure ZeroChunkData (w : Nat) where
  /-- the allocation state -/
  alloc : Alloc
  /-- the total byte count being zeroed -/
  size : Nat
  /-- the base address slot -/
  dst : Nat
  /-- the byte offset from `dst` -/
  offset : Nat
  /-- the state at the start of `zeroBytes` -/
  st : Flat.State w
  /-- the state at the start of this chunk -/
  cur : Flat.State w
  /-- the number of words already zeroed -/
  wordIdx : Nat
  /-- the number of bytes in this chunk -/
  count : Nat

/-- Preconditions for zeroing one chunk inside `zeroBytes_loop_reaches`. This is proof-only
evidence. -/
private structure ZeroChunkReq {w : Nat} (d : ZeroChunkData w) : Prop where
  /-- the full zero operation is ready at `d.st` -/
  ready : ZeroReady d.alloc d.st d.size d.dst d.offset
  /-- the total size exceeds `unrollLimit` -/
  big : ¬d.size ≤ unrollLimit
  /-- the first `w / 8 * d.wordIdx` bytes are zeroed -/
  mem :
    d.cur.mem =
      d.st.mem.writeBytes ((d.st.frame.slots d.dst).toNat + d.offset)
        (Layout.zeros (w / 8 * d.wordIdx))
  /-- this chunk fits inside `d.size` -/
  within : w / 8 * d.wordIdx + d.count ≤ d.size
  /-- the working address slot holds the advanced address -/
  addrSlot :
    d.cur.frame.slots d.alloc.nextSlot =
      BitVec.ofNat w ((d.st.frame.slots d.dst).toNat + w / 8 * d.wordIdx)

/-- Zeroes `d.count` bytes starting at word index `d.wordIdx` using the loop's working address
slot. -/
private theorem zeroBytes_chunk_reaches {d : ZeroChunkData w} (req : ZeroChunkReq d) :
    Reaches ctx
      (seqs
        ((pieces (w / 8) d.count).map fun p =>
          .store p.2 (.slot d.alloc.nextSlot) (d.offset + p.1) (.imm 0)))
      d.cur
      { d.cur with
        mem :=
          d.st.mem.writeBytes ((d.st.frame.slots d.dst).toNat + d.offset)
            (Layout.zeros (w / 8 * d.wordIdx + d.count)) } := by
  have fits :=
    req.ready.fits
      (by
        have hBig := req.big
        simp [unrollLimit] at hBig
        omega)
  have within := req.within
  simpa [req.mem, writeBytes_zeros] using
    zeroPieces_reaches (ctx := ctx) (st := d.cur) (target :=
      ⟨d.alloc.nextSlot, d.offset, d.count,
        (d.st.frame.slots d.dst).toNat + d.offset + w / 8 * d.wordIdx⟩)
      ⟨req.ready.bits, fun hPos => by
        dsimp only at hPos ⊢
        rw [req.addrSlot, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega, fun hPos => by
        dsimp only at hPos ⊢
        omega, by
        dsimp only
        rw [req.mem]
        simpa [Nat.add_assoc] using writable_within req.ready.writable within⟩

/-- Loop branch of `zeroBytes_reaches` when `size` exceeds `unrollLimit`. -/
private theorem zeroBytes_loop_reaches {alloc after : Alloc} {size dst offset : Nat}
    {code : Flat.Stmt} (ready : ZeroReady alloc st size dst offset) (hBig : ¬size ≤ unrollLimit)
    (lowered : zeroBytes (w / 8) size dst offset alloc = .ok (code, after)) :
    ∃ st' charged, ZeroBytesOutcome ctx alloc after size dst offset code st st' charged := by
  have bits := ready.bits
  have below := ready.below
  have haccess : accessOf (w / 8) = pure (if w / 8 = 8 then Flat.Width.w8 else .w4) := by
    rcases bits with rfl | rfl <;> rfl
  simp only [zeroBytes, hBig, ↓reduceIte, haccess, M.bind_ok, freshSlot_ok, wordLoop, addWork_ok,
    M.pure_ok, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_const] at lowered
  obtain ⟨rfl, rfl⟩ := lowered
  have fits :=
    ready.fits
      (by
        simp [unrollLimit] at hBig
        omega)
  let N := alloc.nextSlot
  let x := (st.frame.slots dst).toNat
  let memAt : Nat → Memory := fun n => st.mem.writeBytes (x + offset) (Layout.zeros n)
  let spec : WordLoopSpec :=
    { loop :=
        ⟨w / 8, N + 1, N + 1 + 1, [N],
          .store (if w / 8 = 8 then .w8 else .w4) (.slot N) offset (.imm 0), size / (w / 8)⟩
      temps := []
      memAt := fun i => memAt (w / 8 * i) }
  let st₂ : Flat.State w := { st with frame := st.frame.set N (st.frame.slots dst) }
  have hReady : WordLoop.Ready ctx spec st₂ := by
    refine
      ⟨bits, rfl, show size / (w / 8) < 2 ^ w by rcases bits with rfl | rfl <;> omega, ?_, by
        simp [spec, st₂, memAt, Layout.zeros, writeBytes_nil], fun i s lt at_ => ?_⟩
    · simp [spec]
      omega
    · change i < size / (w / 8) at lt
      have hmul : w / 8 * i + w / 8 ≤ size := by rcases bits with rfl | rfl <;> simp at lt <;> omega
      have hstep :=
        zeroBytes_chunk_reaches (ctx := ctx) (d := ⟨alloc, size, dst, offset, st, s, i, w / 8⟩)
          ⟨ready, hBig, at_.mem, hmul, by simpa [st₂] using at_.addrs N (by simp [spec])⟩
      refine ⟨s.frame, ?_, SameBut.refl _ _⟩
      rcases bits with rfl | rfl <;> simpa [spec, seqs, pieces, Nat.mul_add] using hstep
  obtain ⟨st₄, loopOut⟩ := WordLoop.reaches hReady
  have head := Reaches.seqs_cons (ss := [_]) (Reaches.mov st N (.slot dst)) loopOut.reaches
  have tail :=
    zeroBytes_chunk_reaches (ctx := ctx) (d :=
      ⟨alloc, size, dst, offset, st, st₄, size / (w / 8), size % (w / 8)⟩)
      ⟨ready, hBig, loopOut.atEnd.mem, by
        rw [Nat.div_add_mod]
        exact Nat.le_refl _, by simpa [spec, st₂] using loopOut.atEnd.addrs N (by simp [spec])⟩
  have reach :=
    (Reaches.seqs_append head tail).reset (c := st.cost) (d := size / (w / 8))
      (by simpa [st₂] using loopOut.cost)
  rw [Nat.div_add_mod] at reach
  refine
    ⟨{ st₄ with
        mem := memAt size, cost := st.cost },
      size / (w / 8),
      ⟨by simp, reach,
        ⟨fun n lt => ?_, by simp [loopOut.atEnd.same.1, st₂], by simp [memAt, x],
          loopOut.atEnd.world, rfl⟩⟩⟩
  have hNotLoop : n ∉ spec.loop.counter :: spec.loop.test :: spec.loop.addrs ++ spec.temps := by
    simp [spec]
    omega
  rw [loopOut.atEnd.same.2 n hNotLoop]
  simp [st₂, show n ≠ N by omega]

/-- `zeroBytes` writes zeros over its run and changes no slot allocated before it, zeroing a
long run's words in a loop first. -/
public theorem zeroBytes_reaches {alloc after : Alloc} {size dst offset : Nat} {code : Flat.Stmt}
    (lowered : zeroBytes (w / 8) size dst offset alloc = .ok (code, after))
    (ready : ZeroReady alloc st size dst offset) :
    ∃ st' charged, ZeroBytesOutcome ctx alloc after size dst offset code st st' charged := by
  by_cases hSmall : size ≤ unrollLimit
  · simp only [zeroBytes, hSmall, ↓reduceIte, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    refine
      ⟨_, 0,
        ⟨by simp,
          zeroPieces_reaches (target := ⟨dst, offset, size, (st.frame.slots dst).toNat + offset⟩)
            ⟨ready.bits, fun _ => rfl, ready.fits, ready.writable⟩,
          OnlyFresh.refl _ _⟩⟩
  · exact zeroBytes_loop_reaches ready hSmall lowered

end Millipede.Lower.Sim
