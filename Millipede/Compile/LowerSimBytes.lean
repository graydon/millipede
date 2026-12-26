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
@[expose] public def Reaches {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st st' : Flat.State w) : Prop :=
  ∃ fuel, Flat.exec ctx fuel code st = .normal st'

variable {w : Nat} {ctx : Flat.Ctx w} {st st' mid : Flat.State w} {out : Flat.Outcome w}
  {a b s : Flat.Stmt}

public theorem Reaches.seq (first : Reaches ctx a st mid) (second : Reaches ctx b mid st') :
    Reaches ctx (.seq a b) st st' :=
  let ⟨_, e₁⟩ := first;
  let ⟨_, e₂⟩ := second;
  ⟨_, exec_seq_normal e₁ e₂ (by simp)⟩

public theorem Reaches.skip (st : Flat.State w) : Reaches ctx .skip st st :=
  ⟨1, rfl⟩

/-- A run from a state with `d` more cost reaches the state with `d` more cost. -/
public theorem Reaches.addCost (h : Reaches ctx a st st') (d : Nat) :
    Reaches ctx a { st with cost := st.cost + d } { st' with cost := st'.cost + d } :=
  let ⟨fuel, e⟩ := h;
  ⟨fuel, by
    rw [exec_addCost, e]; rfl⟩

/-- A run that reaches a state with cost `c + d` reaches it as the state with cost `c`, charged
`d` more. -/
private theorem Reaches.reset {c d : Nat} (h : Reaches ctx a st st') (cost : st'.cost = c + d) :
    Reaches ctx a st { ({ st' with cost := c } : Flat.State w) with cost := c + d } := by
  obtain ⟨_, _, _, _⟩ := st'; simp only at cost; subst cost; exact h

public theorem Reaches.skip_inv : Reaches ctx .skip st st' → st' = st
  | ⟨_ + 1, h⟩ => by
    simp only [Flat.exec, Flat.execSimple] at h; cases h; rfl

public theorem Reaches.seqs_cons {ss : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Reaches ctx (seqs ss) mid st') : Reaches ctx (seqs (s :: ss)) st st' := by
  cases ss <;>
    first
    | exact first.seq rest
    | (rw [rest.skip_inv]; exact first)

/-- Some run of the Flat statement `code` from `st` ends with `out`, which is not running out of
fuel. -/
@[expose] public def Ends {w : Nat} (ctx : Flat.Ctx w) (code : Flat.Stmt) (st : Flat.State w)
    (out : Flat.Outcome w) : Prop :=
  out ≠ .outOfFuel ∧ ∃ fuel, Flat.exec ctx fuel code st = out

public theorem Reaches.ends {code : Flat.Stmt} {st st' : Flat.State w} (h : Reaches ctx code st st') :
    Ends ctx code st (.normal st') :=
  ⟨by simp, h⟩

public theorem Ends.seq_normal (first : Reaches ctx a st mid) (second : Ends ctx b mid out) :
    Ends ctx (.seq a b) st out :=
  let ⟨_, e₁⟩ := first;
  let ⟨fueled, _, e₂⟩ := second;
  ⟨fueled, _, exec_seq_normal e₁ e₂ fueled⟩

public theorem Ends.seqs_cons {s y : Flat.Stmt} {ys : List Flat.Stmt} (first : Reaches ctx s st mid)
    (rest : Ends ctx (seqs (y :: ys)) mid out) : Ends ctx (seqs (s :: y :: ys)) st out :=
  Ends.seq_normal first rest

public theorem Ends.seqs_stop {ys : List Flat.Stmt} (first : Ends ctx s st out)
    (stops : ∀ mid, out ≠ .normal mid) : Ends ctx (seqs (s :: ys)) st out := by
  cases ys; · exact first
  let ⟨fueled, _, e⟩ := first; exact ⟨fueled, _, exec_seq_stop e stops⟩

public theorem Ends.br (st : Flat.State w) (depth : Nat) : Ends ctx (.br depth) st (.branch depth st) :=
  ⟨by simp, 1, rfl⟩

public theorem Ends.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Ends ctx b st out) : Ends ctx (.ite cond a b) st out :=
  let ⟨fueled, fuel, e⟩ := h;
  ⟨fueled, fuel + 1, by simpa only [Flat.exec, zero, ↓reduceIte]⟩

public theorem Reaches.ite_true {cond : Flat.Operand} (nonzero : cond.eval st.frame ≠ 0)
    (h : Reaches ctx a st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h;
  ⟨fuel + 1, by
    simp only [Flat.exec, nonzero, ↓reduceIte]; exact e⟩

public theorem Reaches.ite_false {cond : Flat.Operand} (zero : cond.eval st.frame = 0)
    (h : Reaches ctx b st st') : Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h;
  ⟨fuel + 1, by
    simp only [Flat.exec, zero, ↓reduceIte]; exact e⟩

public theorem Ends.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Ends ctx (seqs ys) mid out) (nonempty : ys ≠ []) :
    Ends ctx (seqs (xs ++ ys)) st out := by
  induction xs generalizing st with
  | nil => rwa [(first : Reaches ctx .skip st mid).skip_inv] at second
  | cons x xs ih =>
    match xs, first with
    | [], first =>
      obtain ⟨y, ys', rfl⟩ := List.exists_cons_of_ne_nil nonempty; exact Ends.seqs_cons first second
    | y :: ys', ⟨fuel + 1, h⟩ =>
      simp only [seqs, Flat.exec] at h; split at h
      · exact Ends.seqs_cons ⟨fuel, ‹_›⟩ (ih ⟨fuel, h⟩)
      · next _ hne => exact False.elim (hne mid h)

public theorem Reaches.seqs_append {xs ys : List Flat.Stmt} (first : Reaches ctx (seqs xs) st mid)
    (second : Reaches ctx (seqs ys) mid st') : Reaches ctx (seqs (xs ++ ys)) st st' := by
  cases ys with
  | nil =>
    rw [(second : Reaches ctx .skip mid st').skip_inv, List.append_nil]; exact first
  | cons => exact (Ends.seqs_append first second.ends (by simp)).2

public theorem Reaches.tick (st : Flat.State w) (n : Nat) :
    Reaches ctx (.tick n) st { st with cost := st.cost + n } :=
  ⟨1, rfl⟩

public theorem Reaches.mov (st : Flat.State w) (dst : Nat) (src : Flat.Operand) :
    Reaches ctx (.mov dst src) st { st with frame := st.frame.set dst (src.eval st.frame) } :=
  ⟨1, rfl⟩

public theorem Reaches.bin (st : Flat.State w) (dst : Nat) (op : Flat.BinOp) (lhs rhs : Flat.Operand) :
    Reaches ctx (.bin dst op lhs rhs) st
      { st with frame := st.frame.set dst (op.eval (lhs.eval st.frame) (rhs.eval st.frame)) } :=
  ⟨1, rfl⟩

public theorem Reaches.frameAddr (st : Flat.State w) (dst offset : Nat) :
    Reaches ctx (.frameAddr dst offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.frame.dataAddr + offset)) } :=
  ⟨1, rfl⟩

public theorem Reaches.load {dst : Nat} {width : Flat.Width} {base : Flat.Operand} {offset addr : Nat}
    (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (readable : st.mem.readable addr width.bytes = true) :
    Reaches ctx (.load dst width base offset) st
      { st with frame := st.frame.set dst (BitVec.ofNat w (st.mem.readNat addr width.bytes)) } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, loadWord, at_, readable]⟩

public theorem Reaches.store {width : Flat.Width} {base : Flat.Operand} {offset addr : Nat}
    {src : Flat.Operand} (at_ : effectiveAddr (base.eval st.frame) offset = addr)
    (writable : st.mem.writable addr width.bytes = true) :
    Reaches ctx (.store width base offset src) st
      { st with mem := st.mem.writeNat addr width.bytes (src.eval st.frame).toNat } :=
  ⟨1, by simp [Flat.exec, Flat.execSimple, storeWord, at_, writable]⟩

/-! ## Pieces of a run of bytes -/

/-- The pieces `ps` cover the bytes from offset `start` to offset `stop` in order, each piece
starting where the one before it ends. -/
public def Tiles : List (Nat × Flat.Width) → Nat → Nat → Prop
  | [], start, stop => start = stop
  | (o, width) :: ps, start, stop => o = start ∧ Tiles ps (start + width.bytes) stop

public theorem Tiles.append :
    ∀ {xs ys : List (Nat × Flat.Width)} {a b c : Nat},
      Tiles xs a b → Tiles ys b c → Tiles (xs ++ ys) a c
  | [], _, _, _, _, h₁, h₂ => by
    simp only [Tiles] at h₁; subst h₁; exact h₂
  | (o, width) :: xs, _, _, _, _, ⟨ho, h₁⟩, h₂ => ⟨ho, Tiles.append h₁ h₂⟩

public theorem Tiles.words (wordBytes : Nat) (hw : wordBytes = 4 ∨ wordBytes = 8) :
    ∀ n : Nat,
      Tiles ((List.range n).map fun i =>
          (wordBytes * i, if wordBytes = 8 then Flat.Width.w8 else .w4))
        0 (wordBytes * n)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    exact
      (Tiles.words wordBytes hw n).append
        ⟨rfl, by
          rcases hw with rfl | rfl <;> simp [Flat.Width.bytes, Tiles] <;> omega⟩

/-- The pieces of a run of `size` bytes cover it in order. -/
private theorem pieces_tiles (wordBytes size : Nat) (hw : wordBytes = 4 ∨ wordBytes = 8) :
    Tiles (pieces wordBytes size) 0 size := by
  rcases hw with rfl | rfl
  · unfold pieces; dsimp only
    simp only [show (4 = 8) = False from by decide, ↓reduceIte, decide_false, Bool.false_and,
      Bool.false_eq_true, List.append_nil]
    refine
      Tiles.append (b := 4 * (size / 4) + (if 2 ≤ size % 4 then 2 else 0))
        (Tiles.append (Tiles.words 4 (Or.inl rfl) _) ?_) ?_
    all_goals (repeat' split) <;> simp [Tiles, Flat.Width.bytes] <;> omega
  · unfold pieces; dsimp only
    simp only [↓reduceIte, decide_true, Bool.true_and]
    refine
      Tiles.append (b :=
        8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0) + (if 2 ≤ size % 4 then 2 else 0))
        (Tiles.append (b := 8 * (size / 8) + (if 4 ≤ size % 8 then 4 else 0))
          (Tiles.append (Tiles.words 8 (Or.inr rfl) (size / 8)) ?_) ?_)
        ?_
    all_goals
      by_cases h4 : 4 ≤ size % 8 <;> by_cases h2 : 2 ≤ size % 4 <;>
        by_cases h1 : size % 2 = 1 <;>
        simp [h4, h2, h1, Tiles, Flat.Width.bytes] <;> omega

/-- Each piece of a covering starts at or after the covering's start and ends at or before its
stop. -/
public theorem Tiles.le :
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
private theorem Reaches.tiles (f : Nat × Flat.Width → List Flat.Stmt) (P : Nat → Flat.State w → Prop)
    {wordBytes stop : Nat}
    (step :
      ∀ o width mid,
        width.bytes ≤ wordBytes →
          o + width.bytes ≤ stop →
            P o mid → ∃ st', Reaches ctx (seqs (f (o, width))) mid st' ∧ P (o + width.bytes) st') :
    ∀ {ps : List (Nat × Flat.Width)} {start : Nat} {st : Flat.State w},
      (∀ p ∈ ps, p.2.bytes ≤ wordBytes) →
        Tiles ps start stop →
          P start st → ∃ st', Reaches ctx (seqs (ps.flatMap f)) st st' ∧ P stop st'
  | [], _, st, _, h, hp => ⟨st, .skip st, h ▸ hp⟩
  | (o, width) :: ps, _, _, small, ⟨rfl, h⟩, hp => by
    obtain ⟨mid, first, hmid⟩ :=
      step o width _ (small (o, width) (by simp)) (Tiles.le h) hp
    obtain ⟨st', rest, hst'⟩ :=
      Reaches.tiles f P step (fun p hp => small p (by simp [hp])) h hmid
    exact
      ⟨st', by
        rw [List.flatMap_cons]; exact first.seqs_append rest, hst'⟩

/-- Running the code `f` of each piece of a run of `size` bytes in turn ends with `P size` when
the code of each piece takes `P` from the piece's offset to its end. -/
public theorem Reaches.pieces (f : Nat × Flat.Width → List Flat.Stmt) (P : Nat → Flat.State w → Prop)
    {wordBytes size : Nat} (hw : wordBytes = 4 ∨ wordBytes = 8)
    (step :
      ∀ o width mid,
        width.bytes ≤ wordBytes →
          o + width.bytes ≤ size →
            P o mid → ∃ st', Reaches ctx (seqs (f (o, width))) mid st' ∧ P (o + width.bytes) st')
    (start : P 0 st) :
    ∃ st', Reaches ctx (seqs ((pieces wordBytes size).flatMap f)) st st' ∧ P size st' :=
  Reaches.tiles f P step (pieces_small wordBytes size hw) (pieces_tiles wordBytes size hw) start

/-! ## Bytes and numbers -/

public theorem readBytes_length (mem : Memory) (addr count : Nat) :
    (mem.readBytes addr count).length = count := by
  simp only [Memory.readBytes, List.length_map, List.length_range]

public theorem readBytes_add (mem : Memory) (addr m n : Nat) :
    mem.readBytes addr (m + n) = mem.readBytes addr m ++ mem.readBytes (addr + m) n := by
  simp only [Memory.readBytes, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Nat.add_assoc]

private theorem bytesToNat_append (xs ys : List UInt8) :
    Layout.bytesToNat (xs ++ ys) =
      Layout.bytesToNat xs + 256 ^ xs.length * Layout.bytesToNat ys := by
  induction xs with
  | nil => simp [Layout.bytesToNat]
  | cons b bs ih =>
    simp only [List.cons_append, List.length_cons, Layout.bytesToNat, ih, Nat.pow_succ, Nat.mul_add,
      Nat.mul_left_comm 256, Nat.mul_assoc, Nat.add_assoc]

public theorem bytesToNat_lt (xs : List UInt8) : Layout.bytesToNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b _ ih =>
    have : b.toNat < 256 := b.toNat_lt_size;
    simp only [List.length_cons, Layout.bytesToNat, Nat.pow_succ]; omega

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
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lowLt, Nat.shiftLeft_eq];
  omega

public theorem Width.bytes_pos (width : Flat.Width) : 0 < width.bytes := by cases width <;> decide

public theorem readable_within {mem : Memory} {addr count : Nat} (h : mem.readable addr count = true)
    {start len : Nat} (inside : start + len ≤ count) : mem.readable (addr + start) len = true := by
  simp only [Memory.readable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

public theorem writable_within {mem : Memory} {addr count : Nat} (h : mem.writable addr count = true)
    {start len : Nat} (inside : start + len ≤ count) : mem.writable (addr + start) len = true := by
  simp only [Memory.writable, List.all_eq_true, List.mem_range] at h ⊢
  exact fun i hi => by simpa [Nat.add_assoc] using h (start + i) (by omega)

/-- The address `offset` bytes past a word that holds `base` is `base + offset` when that does not
wrap. -/
public theorem effectiveAddr_ofNat {w base offset : Nat} (fits : base + offset < 2 ^ w) {word : Word w}
    (h : word.toNat = base) : effectiveAddr word offset = base + offset := by
  simp only [effectiveAddr, BitVec.toNat_add, BitVec.toNat_ofNat, h]
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt fits]

@[simp]
public theorem Frame.set_slots {w : Nat} (frame : Flat.Frame w) (n m : Nat) (v : Word w) :
    (frame.set n v).slots m = if m = n then v else frame.slots m :=
  rfl

@[simp]
public theorem Frame.set_dataAddr {w : Nat} (frame : Flat.Frame w) (n : Nat) (v : Word w) :
    (frame.set n v).dataAddr = frame.dataAddr :=
  rfl

/-! ## Reading a number -/

/-- What `bytesToWord` needs of the state it runs from. This is proof-only evidence. -/
public structure WordReadOk {w : Nat} (alloc : Alloc) (st : Flat.State w) (size src offset dst : Nat) :
    Prop where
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

/-- `bytesToWord` leaves the little-endian number of the bytes it reads in its target slot and
changes no other slot allocated before it: each piece's bytes are or-ed in above the rest. -/
public theorem bytesToWord_reaches {alloc after : Alloc} {size src offset dst : Nat} {code : Flat.Stmt}
    (lowered : bytesToWord (w / 8) size src offset dst alloc = .ok (code, after))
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
  obtain ⟨bits, srcLt, dstLt, apart, small, fits, readable⟩ := ok
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases bits with rfl | rfl <;> simp
  have wpos : 0 < w := by rcases bits with rfl | rfl <;> decide
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
    simpa only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
  generalize hbase : (st.frame.slots src).toNat + offset = base at fits readable ⊢
  let numberOf : Nat → Word w := fun c =>
    BitVec.ofNat w (Layout.bytesToNat (st.mem.readBytes base c))
  obtain ⟨st', run, done⟩ :=
    Reaches.pieces (ctx := ctx) (wordBytes := w / 8) (size := size)
      (fun (o, w) =>
        [.load alloc.nextSlot w (.slot src) (offset + o),
          .bin alloc.nextSlot .shl (.slot alloc.nextSlot) (.imm (8 * o)),
          .bin dst .bor (.slot dst) (.slot alloc.nextSlot)])
      (fun c st' => OnlyFresh alloc { st with frame := st.frame.set dst (numberOf c) } st')
      wb
      (fun o width mid _ inside fresh => by
        have widthPos := Width.bytes_pos width;
        have target : mid.frame.slots dst = numberOf o := by simpa using fresh.slots dst dstLt
        have loaded :=
          Reaches.load (ctx := ctx) (st := mid) (dst := alloc.nextSlot) (width := width) (base :=
            .slot src) (offset := offset + o) (addr := base + o)
            (by
              rw [← hbase, Nat.add_assoc, Flat.Operand.eval, fresh.slots src srcLt];
              exact effectiveAddr_ofNat (by omega) (by simp [Ne.symm apart]))
            (by
              rw [fresh.mem]; exact readable_within readable (by omega))
        refine
          ⟨_,
            Reaches.seqs_cons loaded
              (Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _)),
            { fresh with slots := fun n lt => ?_ }⟩
        have := fresh.slots n lt
        by_cases hn : n = dst
        · subst hn
          have hsh : 8 * o % 2 ^ w % w = 8 * o := by
            rcases bits with rfl | rfl <;> omega
          simpa only [numberOf, Flat.Operand.eval, Flat.BinOp.eval, Frame.set_slots,
            show n ≠ alloc.nextSlot by omega, ↓reduceIte, target, fresh.mem, readNat_eq_bytesToNat,
            BitVec.toNat_ofNat, hsh] using
            orPiece bits st.mem base o width.bytes (by omega)
        · simp only [Frame.set_slots, show n ≠ alloc.nextSlot by omega, ite_false, hn, this])
      (st := { st with frame := st.frame.set dst (BitVec.ofNat w 0) })
      (by
        simpa only [numberOf, Memory.readBytes, Layout.bytesToNat, List.range_zero,
          List.map_nil] using OnlyFresh.refl _ _)
  exact ⟨st', Reaches.seqs_cons (Reaches.mov st dst (.imm 0)) run, done⟩

/-! ## Values in memory -/

/-- Chunks that each take `size` bytes, made by a step that may fail, take `size` bytes per
element together. -/
public theorem mapM_flatten_length {α : Type} {f : α → Option (List UInt8)} {size : Nat}
    (each : ∀ x chunk, f x = some chunk → chunk.length = size) :
    ∀ (xs : List α) (chunks : List (List UInt8)),
      xs.mapM f = some chunks → chunks.flatten.length = xs.length * size
  | [], chunks, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; simp
  | x :: xs, chunks, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨chunk, hx, rest, hrest, rfl⟩ := h
    simp [each x chunk hx, mapM_flatten_length each xs rest hrest, Nat.add_mul, Nat.add_comm]

mutual
/-- A value's bytes with its references as addresses take its type's size. -/
public theorem Ty.encodeIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (ty : Ty) → ∀ v bytes, Ty.encodeIn width homeOf ty v = some bytes → bytes.length = ty.size width
  | .unit, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq, Option.some.injEq] at h; subst h; rfl
  | .scalar s, v, bytes, h => (Layout.roundTrip width (.scalar s) v bytes h).1
  | .arr elem len, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h;
    next same =>
      obtain ⟨chunks, hchunks, rfl⟩ := h
      rw [mapM_flatten_length (Ty.encodeIn_length width homeOf elem) _ chunks hchunks, same]; rfl
  | .struct fields _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨inner, hinner, rfl⟩ := h
    have := TyList.encodeFieldsIn_length width homeOf fields _ 0 inner hinner
    have :=
      Layout.roundUp_ge (Layout.fieldsEnd (fields.shapes width) 0)
        (Layout.maxAlign (fields.shapes width)) (Layout.maxAlign_pos _)
    simp only [Ty.size, Ty.shape, Layout.structShape, List.length_append, Layout.zeros_length] at *;
    omega
  | .enum payloads _, v, bytes, h => by
    cases v <;> simp only [Ty.encodeIn, reduceCtorEq] at h
    split at h <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨payload, hpayload, rfl⟩ := h
    exact
      (Layout.enumBytes_spec width _ ‹_›
          (TyList.encodeAtIn_length width homeOf payloads _ _ payload hpayload)).size
  | .ref _ _, v, bytes, h => by
    cases v <;> simp [Ty.encodeIn] at h; obtain ⟨_, _, rfl⟩ := h;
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
    cases vs <;> simp only [TyList.encodeFieldsIn, reduceCtorEq, Option.some.injEq] at h; subst h;
    exact Nat.add_zero _
  | .cons t ts, [], _, _, h => by simp only [TyList.encodeFieldsIn, reduceCtorEq] at h
  | .cons t ts, v :: rest, offset, bytes, h => by
    simp only [TyList.encodeFieldsIn] at h; split at h <;> cases h
    have := Layout.roundUp_ge offset (t.align width) (Ty.align_pos width t)
    have := Ty.encodeIn_length width homeOf t v _ ‹_›;
    have := TyList.encodeFieldsIn_length width homeOf ts rest _ _ ‹_›
    simp only [Ty.size, Ty.align, TyList.shapes, Layout.fieldsEnd, List.length_append,
      Layout.zeros_length] at *;
    omega
/-- The payload of constructor `tag`, with references as addresses, fits in the largest
payload. -/
private theorem TyList.encodeAtIn_length (width : Width) (homeOf : Path → Option PathHome) :
    (payloads : TyList) →
      ∀ tag v bytes,
        TyList.encodeAtIn width homeOf payloads tag v = some bytes →
          bytes.length ≤ Layout.maxSize (payloads.shapes width)
  | .nil, _, _, _, h => by simp only [TyList.encodeAtIn, reduceCtorEq] at h
  | .cons t ts, 0, v, bytes, h => Ty.encodeIn_length width homeOf t v bytes h ▸ Nat.le_max_left _ _
  | .cons t ts, k + 1, v, bytes, h => by
    have := TyList.encodeAtIn_length width homeOf ts k v bytes h;
    simp only [TyList.shapes, Layout.maxSize]; omega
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
@[expose] public def blockExit : Flat.Outcome w → Flat.Outcome w
  | .branch 0 st => .normal st
  | .branch (d + 1) st => .branch d st
  | out => out

/-- How a `loop` ends when its body ends with `out`, which is not `br 0`. -/
@[expose] public def loopExit : Flat.Outcome w → Flat.Outcome w
  | .branch (d + 1) st => .branch d st
  | out => out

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
    rcases step i st le holds with ⟨lt, -⟩ | ⟨out, ends, notNext, ok⟩; · omega
    exact ⟨out, loopExit_step ends notNext, ok⟩
  | k + 1, i, st, h, le, holds => by
    rcases step i st le holds with ⟨lt, st', ⟨-, fuel, e⟩, next⟩ | ⟨out, ends, notNext, ok⟩
    · obtain ⟨out, ⟨fueled, fuel', e'⟩, ok⟩ :=
        Ends.loop_aux inv done count step k (i + 1) st' (by omega) (by omega) next
      exact
        ⟨out,
          ⟨fueled, max fuel fuel' + 1, by
            simp only [Flat.exec, exec_more e (by simp) (Nat.le_max_left _ _)];
            exact exec_more e' fueled (Nat.le_max_right _ _)⟩,
          ok⟩
    · exact ⟨out, loopExit_step ends notNext, ok⟩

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

public theorem writeBytes_nil (mem : Memory) (addr : Nat) : mem.writeBytes addr [] = mem := by
  cases mem; simp only [Memory.writeBytes, List.length_nil]; congr; funext a; simp; omega

public theorem writeBytes_append (mem : Memory) (addr : Nat) (xs ys : List UInt8) :
    (mem.writeBytes addr xs).writeBytes (addr + xs.length) ys = mem.writeBytes addr (xs ++ ys) := by
  cases mem; simp only [Memory.writeBytes, List.length_append, Memory.mk.injEq, and_true]; funext a
  by_cases hys : addr + xs.length ≤ a ∧ a < addr + xs.length + ys.length
  · simp [hys, show addr ≤ a ∧ a < addr + (xs.length + ys.length) by omega,
      List.getElem?_append_right (by omega : xs.length ≤ a - addr),
      show a - addr - xs.length = a - (addr + xs.length) by omega]
  · by_cases hxs : addr ≤ a ∧ a < addr + xs.length
    · simp [hys, hxs, show a < addr + (xs.length + ys.length) by omega,
        List.getElem?_append_left (by omega : a - addr < xs.length)]
    · simp [hys, hxs, show ¬(addr ≤ a ∧ a < addr + (xs.length + ys.length)) by omega]

public theorem readBytes_writeBytes_apart (mem : Memory) {addr count at_ : Nat} (data : List UInt8)
    (apart : addr + count ≤ at_ ∨ at_ + data.length ≤ addr) :
    (mem.writeBytes at_ data).readBytes addr count = mem.readBytes addr count := by
  simp only [Memory.readBytes, Memory.writeBytes]
  exact
    List.map_congr_left fun i mem => by
      simp at mem;
      simp only [show ¬(at_ ≤ addr + i ∧ addr + i < at_ + data.length) from by omega, ↓reduceIte]

@[simp]
public theorem readable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8) (addr count : Nat) :
    (mem.writeBytes at_ data).readable addr count = mem.readable addr count :=
  rfl

@[simp]
public theorem writable_writeBytes (mem : Memory) (at_ : Nat) (data : List UInt8) (addr count : Nat) :
    (mem.writeBytes at_ data).writable addr count = mem.writable addr count :=
  rfl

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
@[expose] public def ByteCopy.after (copy : ByteCopy) (count : Nat) : Memory :=
  copy.mem.writeBytes copy.dst (copy.mem.readBytes copy.src count)

private theorem ByteCopy.after_zero (copy : ByteCopy) : copy.after 0 = copy.mem := by
  simp [ByteCopy.after, Memory.readBytes, writeBytes_nil]

/-- The frame `frame'` differs from `frame` at most in the slots `temps`. -/
public def SameBut (temps : List Nat) (frame frame' : Flat.Frame w) : Prop :=
  frame'.dataAddr = frame.dataAddr ∧ ∀ n, n ∉ temps → frame'.slots n = frame.slots n

public theorem SameBut.refl (temps : List Nat) (frame : Flat.Frame w) : SameBut temps frame frame :=
  ⟨rfl, fun _ _ => rfl⟩

public theorem SameBut.set {temps : List Nat} {frame frame' : Flat.Frame w}
    (h : SameBut temps frame frame') {n : Nat} (mem : n ∈ temps) (v : Word w) :
    SameBut temps frame (frame'.set n v) :=
  ⟨h.1, fun m out => by
    simp only [Frame.set_slots, show m ≠ n from fun eq => out (eq ▸ mem), ite_false, h.2 m out]⟩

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

/-- What a run of pieces needs of the state it runs from: the bytes before it are copied and its
address slots hold the run's addresses at its start. This is proof-only evidence. -/
public structure PiecesRun.Ready {w : Nat} (copy : ByteCopy) (r : PiecesRun) (st : Flat.State w) :
    Prop where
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

/-- A run of pieces copies its bytes and changes only its temporary slot. Each piece loads the
next bytes of the source, which the copy has not written, and stores them at the destination. -/
public theorem PiecesRun.reaches {w : Nat} (hw : w = 32 ∨ w = 64) {ctx : Flat.Ctx w}
    {copy : ByteCopy} {r : PiecesRun} {st : Flat.State w} (ready : r.Ready copy st) :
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
  obtain
    ⟨⟨srcFits, dstFits, readable, writable, apart⟩, inside, mem, srcAt, dstAt, srcApart,
      dstApart⟩ :=
    ready
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases hw with rfl | rfl <;> simp
  obtain ⟨st', run, stMem, world, cost, same⟩ :=
    Reaches.pieces (ctx := ctx) (wordBytes := w / 8) (size := r.count)
      (fun x =>
        [.load r.temp x.2 (.slot r.src) (r.srcOffset + x.1),
          .store x.2 (.slot r.dst) (r.dstOffset + x.1) (.slot r.temp)])
      (fun c st' =>
        st'.mem = copy.after (r.start + c) ∧
          st'.world = st.world ∧ st'.cost = st.cost ∧ SameBut [r.temp] st.frame st'.frame)
      wb
      (fun o width mid widthLe within ⟨midMem, world, cost, same⟩ => by
        have widthPos := Width.bytes_pos width; have := srcAt (by omega); have := dstAt (by omega)
        have pow : (256 : Nat) ^ width.bytes ≤ 2 ^ w := by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by rcases hw with rfl | rfl <;> omega)
        have bytesLen := readBytes_length copy.mem (copy.src + (r.start + o)) width.bytes
        have readSame :
          mid.mem.readBytes (copy.src + (r.start + o)) width.bytes =
            copy.mem.readBytes (copy.src + (r.start + o)) width.bytes := by
          rw [midMem, ByteCopy.after,
            readBytes_writeBytes_apart _ _
              (by
                rw [readBytes_length]; rcases apart with h | h | h <;> omega)]
        have loaded :=
          Reaches.load (ctx := ctx) (st := mid) (dst := r.temp) (width := width) (base :=
            .slot r.src) (offset := r.srcOffset + o) (addr := copy.src + (r.start + o))
            (by
              rw [Flat.Operand.eval,
                same.2 _ (by simp only [List.mem_singleton, srcApart, not_false_eq_true])];
              exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
            (by
              rw [midMem];
              simpa only [ByteCopy.after, readable_writeBytes, Nat.add_assoc] using
                readable_within readable (show r.start + o + width.bytes ≤ copy.size by omega))
        have small := bytesToNat_lt (copy.mem.readBytes (copy.src + (r.start + o)) width.bytes)
        let word : Word w :=
          BitVec.ofNat w (mid.mem.readNat (copy.src + (r.start + o)) width.bytes)
        have stored :=
          Reaches.store (ctx := ctx) (st := { mid with frame := mid.frame.set r.temp word })
            (width := width) (base := .slot r.dst) (src := .slot r.temp) (offset := r.dstOffset + o)
            (addr := copy.dst + (r.start + o))
            (by
              simp only [Flat.Operand.eval, Frame.set_slots, dstApart, ite_false,
                same.2 _
                    (by simp only [List.mem_singleton, dstApart, not_false_eq_true] :
                      r.dst ∉ [r.temp])]
              exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
            (by
              rw [midMem];
              simpa only [ByteCopy.after, writable_writeBytes, Nat.add_assoc] using
                writable_within writable (show r.start + o + width.bytes ≤ copy.size by omega))
        refine
          ⟨_, Reaches.seqs_cons loaded stored, ?_, world, cost,
            same.set (by simp only [List.mem_singleton]) word⟩
        simp only [Flat.Operand.eval, Frame.set_slots, ite_true, word, BitVec.toNat_ofNat,
          readNat_eq_bytesToNat, readSame, bytesLen] at small ⊢
        have back := natBytes_bytesToNat (copy.mem.readBytes (copy.src + (r.start + o)) width.bytes)
        have shift :=
          writeBytes_append copy.mem copy.dst (copy.mem.readBytes copy.src (r.start + o))
            (copy.mem.readBytes (copy.src + (r.start + o)) width.bytes)
        rw [readBytes_length] at shift back
        rw [Nat.mod_eq_of_lt (by omega), Memory.writeNat, back, midMem, ByteCopy.after, shift, ←
          readBytes_add, ByteCopy.after, Nat.add_assoc])
      (st := st) ⟨by simp only [mem, Nat.add_zero], rfl, rfl, SameBut.refl _ _⟩
  refine ⟨st'.frame, ?_, same⟩; cases st; cases st'; simp only at stMem world cost ⊢;
  subst world cost; exact stMem ▸ run

/-! ## Loops over words -/

private theorem SameBut.trans_sub {temps more : List Nat} {f g h : Flat.Frame w} (first : SameBut temps f g)
    (second : SameBut more g h) (sub : ∀ n ∈ more, n ∈ temps) : SameBut temps f h :=
  ⟨second.1.trans first.1, fun n out => (second.2 n fun m => out (sub n m)).trans (first.2 n out)⟩

/-- The code that advances each address slot of a list by `wordBytes`. -/
private def advance (wordBytes : Nat) (addrs : List Nat) : List Flat.Stmt :=
  addrs.map fun a => .bin a .add (.slot a) (.imm wordBytes)

/-- Advancing distinct address slots adds `wordBytes` to each and changes no other slot. -/
private theorem Reaches.advance {wordBytes : Nat} {addrs : List Nat} (nodup : addrs.Nodup)
    (st : Flat.State w) :
    ∃ frame',
      Reaches ctx (seqs (advance wordBytes addrs)) st { st with frame := frame' } ∧
        SameBut addrs st.frame frame' ∧
        ∀ a ∈ addrs, frame'.slots a = st.frame.slots a + BitVec.ofNat w wordBytes := by
  induction addrs generalizing st with
  | nil => exact ⟨st.frame, Reaches.skip st, SameBut.refl _ _, by simp⟩
  | cons a rest ih =>
    obtain ⟨notIn, nodup⟩ := List.nodup_cons.1 nodup
    obtain ⟨frame', run, same, adv⟩ := ih nodup _
    refine
      ⟨frame', Reaches.seqs_cons (Reaches.bin st a .add (.slot a) (.imm wordBytes)) run,
        ((SameBut.refl (a :: rest) _).set (by simp) _).trans_sub same
          (fun _ => List.mem_cons_of_mem _),
        fun b mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [same.2 _ notIn]; simp [Flat.BinOp.eval, Flat.Operand.eval]
    · rw [adv _ mem]; simp [Frame.set_slots, show b ≠ a from fun e => notIn (e ▸ mem)]

/-- The loop `wordLoop` writes: its word size, its counter and test slots, the address slots it
advances by `wordBytes` after each word, the code of one word, and the number of words. This is
data. -/
public structure WordLoop where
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
public def WordLoop.body (c : WordLoop) : Flat.Stmt :=
  seqs
    ([.bin c.test .ult (.slot c.counter) (.imm c.words), .ite (.slot c.test) .skip (.br 1), .tick 1,
        c.piece] ++
      advance c.wordBytes c.addrs ++
      [.bin c.counter .add (.slot c.counter) (.imm 1), .br 0])

/-- The state `st` of a word loop started from `st₀` after `i` iterations, whose pieces leave
memory `memAt i` and change the slots `temps`. This is proof-only evidence. -/
public structure WordLoop.At {w : Nat} (c : WordLoop) (temps : List Nat) (memAt : Nat → Memory)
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

/-- What a word loop needs: its word size fits, its slots are distinct, its count fits a word, and
each piece takes the loop from one iteration's memory to the next's, changing only the slots
`temps`. This is proof-only evidence. -/
public structure WordLoop.Ready {w : Nat} (ctx : Flat.Ctx w) (c : WordLoop) (temps : List Nat)
    (memAt : Nat → Memory) (st₀ : Flat.State w) : Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the word size matches -/
  wb : c.wordBytes = w / 8
  /-- the number of words fits a word -/
  wordsFit : c.words < 2 ^ w
  /-- the loop's slots are distinct -/
  distinct : (c.counter :: c.test :: c.addrs ++ temps).Nodup
  /-- a piece writes the next word -/
  piece :
    ∀ i st,
      i < c.words →
        c.At temps memAt st₀ st i →
        ∃ frame',
          Reaches ctx c.piece st
              { st with
                frame := frame', mem := memAt (i + 1) } ∧
            SameBut temps st.frame frame'

/-- A word loop from a state whose memory is `memAt 0` runs its pieces: its counter starts at
zero, and while words are left the body charges one unit, runs one and branches back, and then
it leaves by `br 1`. -/
public theorem WordLoop.reaches {w : Nat} {ctx : Flat.Ctx w} {c : WordLoop} {temps : List Nat}
    {memAt : Nat → Memory} {st₀ : Flat.State w} (ready : c.Ready ctx temps memAt st₀)
    (mem : st₀.mem = memAt 0) :
    ∃ st',
      Reaches ctx (seqs [.mov c.counter (.imm 0), .block (.loop c.body)]) st₀ st' ∧
        c.At temps memAt st₀ st' c.words ∧ st'.cost = st₀.cost + c.words := by
  obtain ⟨bits, _, wordsFit, distinct, piece⟩ := ready
  have wpos : 0 < w := by rcases bits with rfl | rfl <;> decide
  have addrsNodup :=
    ((List.nodup_cons.1 (List.nodup_cons.1 distinct).2).2).sublist
      (List.sublist_append_left c.addrs temps)
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at distinct
  obtain ⟨⟨counterTest, counterAddrs, counterTemps⟩, ⟨testAddrs, testTemps⟩, apart⟩ := distinct
  let st : Flat.State w := { st₀ with frame := st₀.frame.set c.counter 0 }
  obtain ⟨out, ends, st', rfl, at_, cost⟩ :=
    Ends.loop (ctx := ctx) (body := c.body)
      (fun i st' => c.At temps memAt st₀ st' i ∧ st'.cost = st₀.cost + i)
      (fun out =>
        ∃ st',
          out = .branch 1 st' ∧ c.At temps memAt st₀ st' c.words ∧ st'.cost = st₀.cost + c.words)
      c.words
      (fun i st le ⟨at_, cost⟩ => by
        let st₁ : Flat.State w :=
          { st with frame := st.frame.set c.test (if i < c.words then 1 else 0) }
        have at₁ : c.At temps memAt st₀ st₁ i :=
          { at_ with
            addrs := fun a mem => by
              simp only [st₁, Frame.set_slots, show a ≠ c.test from fun e => testAddrs (e ▸ mem),
                ite_false, at_.addrs a mem]
            counter := by simp [st₁, counterTest, at_.counter], same := at_.same.set (by simp) _ }
        have tested : Reaches ctx (.bin c.test .ult (.slot c.counter) (.imm c.words)) st st₁ := by
          simpa only [Flat.BinOp.eval, Flat.Operand.eval, at_.counter, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show i < 2 ^ w by omega), Nat.mod_eq_of_lt wordsFit] using
            Reaches.bin (ctx := ctx) st c.test .ult (.slot c.counter) (.imm c.words)
        rcases Nat.lt_or_eq_of_le le with left | rfl
        · have passed :=
            Reaches.ite_true (ctx := ctx) (cond := .slot c.test) (b := .br 1)
              (by
                simp only [st₁, Flat.Operand.eval, Frame.set_slots, left, ↓reduceIte]
                intro h; have h0 := congrArg BitVec.toNat h
                simp [Nat.mod_eq_of_lt (show 1 < 2 ^ w by rcases bits with rfl | rfl <;> decide)] at h0)
              (Reaches.skip st₁)
          obtain ⟨frame₂, pieced, same₂⟩ :=
            piece i { st₁ with cost := st₁.cost + 1 } left
              ⟨at₁.mem, at₁.world, at₁.addrs, at₁.counter, at₁.same⟩
          obtain ⟨frame₃, advanced, same₃, adv₃⟩ :=
            Reaches.advance (ctx := ctx) (wordBytes := c.wordBytes) addrsNodup
              { st₁ with
                frame := frame₂, mem := memAt (i + 1), cost := st₁.cost + 1 }
          exact
            .inl
              ⟨left, _,
                Ends.seqs_append
                  (Reaches.seqs_append
                    (Reaches.seqs_cons tested
                      (Reaches.seqs_cons passed (Reaches.seqs_cons (Reaches.tick st₁ 1) pieced)))
                    advanced)
                  (Ends.seqs_cons (Reaches.bin _ _ _ _ _) (Ends.br _ 0))
                  (by simp only [ne_eq, reduceCtorEq, not_false_eq_true]),
                ⟨rfl, at_.world, fun a mem => by
                  simp only [Frame.set_slots,
                    show a ≠ c.counter from fun e => counterAddrs (e ▸ mem), ite_false, adv₃ a mem]
                  rw [same₂.2 a fun t => (List.nodup_append.1 apart).2.2 a mem a t rfl,
                    at₁.addrs a mem, BitVec.ofNat_add_ofNat, Nat.mul_succ, Nat.add_assoc],
                  by
                  simp only [Frame.set_slots, ite_true, Flat.BinOp.eval, Flat.Operand.eval,
                    (same₃.2 _ counterAddrs).trans (same₂.2 _ counterTemps), at₁.counter,
                    BitVec.ofNat_add_ofNat],
                  ((at₁.same.trans_sub same₂ fun _ h =>
                            List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_append_right _ h))).trans_sub
                        same₃ fun _ h =>
                        List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_append_left _ h))).set
                    (by simp) _⟩,
                by simp only [st₁, cost, Nat.add_assoc]⟩
        · exact
            .inr
              ⟨.branch 1 st₁,
                Ends.seqs_cons tested
                  (Ends.seqs_stop
                    (Ends.ite_false (by simp [st₁, Flat.Operand.eval]) (Ends.br st₁ 1)) (by simp)),
                by simp, st₁, rfl, at₁, cost⟩)
      0 st (Nat.zero_le _)
      ⟨⟨mem, rfl, fun a h => by simp [st, show a ≠ c.counter from fun e => counterAddrs (e ▸ h)], by
          simp [st], (SameBut.refl _ _).set (by simp) _⟩,
        rfl⟩
  exact
    ⟨st',
      Reaches.seqs_cons (Reaches.mov _ _ _) (ss := [_])
        (Ends.block ends : Ends ctx _ st (.normal st')).2,
      at_, cost⟩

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

/-- `copyBytes` writes the source's bytes over the destination and changes no slot allocated
before it, copying a long run's words in a loop first. -/
public theorem copyBytes_reaches {alloc after : Alloc} {slots : CopySlots} {copy : ByteCopy}
    {code : Flat.Stmt}
    (lowered :
      copyBytes (w / 8) copy.size slots.src slots.srcOffset slots.dst slots.dstOffset alloc =
        .ok (code, after))
    (ready : slots.Ready alloc st copy) :
    ∃ st' charged,
      alloc.work + charged ≤ after.work ∧
        Reaches ctx code st { st' with cost := st'.cost + charged } ∧
        OnlyFresh alloc { st with mem := copy.after copy.size } st' := by
  obtain ⟨bits, srcBelow, dstBelow, ok, mem, srcAt, dstAt⟩ := ready
  have wbPos : 0 < w / 8 := by rcases bits with rfl | rfl <;> decide
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, lowered⟩ := by
    simpa only [copyBytes, M.bind_ok, freshSlot_ok] using lowered
  split at lowered
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    obtain ⟨frame', run, same⟩ :=
      PiecesRun.reaches bits (ctx := ctx) (copy := copy)
        (r := ⟨slots, alloc.nextSlot, 0, copy.size⟩) (st := st)
        ⟨ok, by simp, by simp [mem, ByteCopy.after_zero], fun _ => by simpa using srcAt, fun _ => by
          simpa using dstAt, Nat.ne_of_lt srcBelow, Nat.ne_of_lt dstBelow⟩
    exact
      ⟨{ st with
          frame := frame', mem := copy.after (0 + copy.size) },
        0, by simp, run, fun n lt => by
        simpa using
          same.2 n
            (by
              simp; omega),
        same.1, by simp, rfl, rfl⟩
  · have haccess : accessOf (w / 8) = pure (if w / 8 = 8 then Flat.Width.w8 else .w4) := by
      rcases bits with rfl | rfl <;> rfl
    rw [haccess] at lowered
    obtain ⟨rfl, rfl⟩ := by
      simpa only [M.bind_ok, freshSlot_ok, wordLoop, addWork_ok, M.pure_ok, and_assoc,
        exists_and_left, exists_eq_left, exists_eq_left', exists_const] using lowered
    have := ok.srcFits; have := ok.dstFits; let N := alloc.nextSlot
    let c : WordLoop :=
      ⟨w / 8, N + 1 + 1 + 1, N + 1 + 1 + 1 + 1, [N + 1, N + 1 + 1],
        seqs
          [.load N (if w / 8 = 8 then .w8 else .w4) (.slot (N + 1)) slots.srcOffset,
            .store (if w / 8 = 8 then .w8 else .w4) (.slot (N + 1 + 1)) slots.dstOffset (.slot N)],
        copy.size / (w / 8)⟩
    let st₂ : Flat.State w :=
      { st with
        frame :=
          (st.frame.set (N + 1) (st.frame.slots slots.src)).set (N + 1 + 1)
            (st.frame.slots slots.dst) }
    have moved :
      Reaches ctx (seqs [.mov (N + 1) (.slot slots.src), .mov (N + 1 + 1) (.slot slots.dst)]) st
        st₂ := by
      simpa [st₂, Flat.Operand.eval, show slots.dst ≠ N + 1 by omega] using
        (Reaches.mov (ctx := ctx) st (N + 1) (.slot slots.src)).seqs_cons (ss :=
          [.mov (N + 1 + 1) (.slot slots.dst)]) (Reaches.mov _ _ _)
    have step :
      ∀ st' k cnt,
        st'.mem = copy.after (w / 8 * k) →
          w / 8 * k + cnt ≤ copy.size →
          st'.frame.slots (N + 1) =
            BitVec.ofNat w ((st.frame.slots slots.src).toNat + w / 8 * k) →
          st'.frame.slots (N + 1 + 1) =
            BitVec.ofNat w ((st.frame.slots slots.dst).toNat + w / 8 * k) →
          ∃ frame',
            Reaches ctx
                (seqs
                  ((pieces (w / 8) cnt).flatMap fun x =>
                    [.load N x.2 (.slot (N + 1)) (slots.srcOffset + x.1),
                      .store x.2 (.slot (N + 1 + 1)) (slots.dstOffset + x.1) (.slot N)]))
                st'
                { st' with
                  frame := frame', mem := copy.after (w / 8 * k + cnt) } ∧
              SameBut [N] st'.frame frame' :=
      fun st' k cnt m hc s' d' =>
      PiecesRun.reaches bits
        (r := ⟨⟨N + 1, slots.srcOffset, N + 1 + 1, slots.dstOffset⟩, N, w / 8 * k, cnt⟩)
        ⟨ok, hc, m, fun h => by
          dsimp at h ⊢; rw [s', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun h => by
          dsimp at h ⊢; rw [d', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, by
          dsimp; omega, by
          dsimp; omega⟩
    have ready : c.Ready ctx [N] (fun i => copy.after (w / 8 * i)) st₂ := by
      refine
        ⟨bits, rfl, show copy.size / (w / 8) < 2 ^ w by rcases bits with rfl | rfl <;> omega,
          by simp [c]; omega, fun i s lt at_ => ?_⟩
      change i < copy.size / (w / 8) at lt
      have hmul : w / 8 * i + w / 8 ≤ copy.size := by
        rcases bits with rfl | rfl <;> simp at lt <;> omega
      obtain ⟨frame', copied, same⟩ :=
        step s i (w / 8) at_.mem hmul (by simpa [st₂] using at_.addrs (N + 1) (by simp [c]))
          (by simpa [st₂] using at_.addrs (N + 1 + 1) (by simp [c]))
      refine ⟨frame', ?_, same⟩
      rcases bits with rfl | rfl <;> simpa [c, pieces, Nat.mul_add] using copied
    obtain ⟨st₄, looped, ⟨mem₄, world₄, addrs₄, -, same₄⟩, cost₄⟩ :=
      WordLoop.reaches ready (by simp [st₂, mem, ByteCopy.after_zero])
    obtain ⟨frame', tail, same⟩ :=
      step st₄ (copy.size / (w / 8)) (copy.size % (w / 8)) mem₄ (by
        rw [Nat.div_add_mod]; exact Nat.le_refl _)
        (by simpa [c, st₂] using addrs₄ (N + 1) (by simp [c]))
        (by simpa [c, st₂] using addrs₄ (N + 1 + 1) (by simp [c]))
    have reach :=
      (Reaches.seqs_append (Reaches.seqs_append (ys := [_]) moved looped) tail).reset (c := st.cost)
        (d := copy.size / (w / 8)) (by simpa only [st₂] using cost₄)
    rw [Nat.div_add_mod] at reach
    refine
      ⟨{ st₄ with
          frame := frame', mem := copy.after copy.size, cost := st.cost },
        copy.size / (w / 8), by simp only [Nat.le_refl], reach, ⟨fun n lt => ?_, ?_, ?_, world₄, rfl⟩⟩
    · rw [same.2 n
          (by
            simp only [List.mem_singleton]; omega),
        same₄.2 n
          (by
            simp [c]; omega)]
      simp only [st₂, Frame.set_slots, show n ≠ N + 1 by omega, show n ≠ N + 1 + 1 by omega,
        ite_false]
    all_goals simp only [same.1, same₄.1, st₂, Frame.set_dataAddr]

/-! ## `zeroBytes` -/

private theorem writeBytes_zeros (mem : Memory) (addr m n : Nat) :
    (mem.writeBytes addr (Layout.zeros m)).writeBytes (addr + m) (Layout.zeros n) =
      mem.writeBytes addr (Layout.zeros (m + n)) := by
  simpa [Layout.zeros, List.replicate_append_replicate] using
    writeBytes_append mem addr (Layout.zeros m) (Layout.zeros n)

/-- The stores of zeros over the pieces of a run of `count` bytes write zeros over the run. -/
private theorem zeroPieces_reaches {w : Nat} (hw : w = 32 ∨ w = 64) {ctx : Flat.Ctx w}
    {st : Flat.State w} {base off count addr : Nat}
    (at_ : 0 < count → (st.frame.slots base).toNat + off = addr)
    (fits : 0 < count → addr + count ≤ 2 ^ w) (writable : st.mem.writable addr count = true) :
    Reaches ctx
      (seqs ((pieces (w / 8) count).map fun x => .store x.2 (.slot base) (off + x.1) (.imm 0)))
      st { st with mem := st.mem.writeBytes addr (Layout.zeros count) } := by
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases hw with rfl | rfl <;> simp
  have zero : ∀ width : Flat.Width, Memory.natBytes 0 width.bytes = Layout.zeros width.bytes :=
    fun width => by cases width <;> decide
  obtain ⟨st', run, rfl⟩ :=
    Reaches.pieces (ctx := ctx) (wordBytes := w / 8) (size := count)
      (fun x => [Flat.Stmt.store x.2 (.slot base) (off + x.1) (.imm 0)])
      (fun c st' => st' = { st with mem := st.mem.writeBytes addr (Layout.zeros c) })
      wb
      (fun o width mid _ inside h => by
        have := Width.bytes_pos width
        exact
          ⟨_,
            Reaches.store (ctx := ctx) (width := width) (base := .slot base) (offset := off + o)
              (src := .imm 0) (addr := addr + o) (st := mid)
              (effectiveAddr_ofNat (w := w) (base := (st.frame.slots base).toNat) (offset :=
                  off + o)
                  (by
                    have := fits (by omega); omega)
                  (by
                    rw [h]; rfl) |>.trans
                (by
                  have := at_ (by omega); omega))
              (by
                rw [h];
                simpa using writable_within writable (show o + width.bytes ≤ count by omega)),
            by
            simp only [h, Flat.Operand.eval, BitVec.toNat_ofNat, Nat.zero_mod, Memory.writeNat,
              zero, writeBytes_zeros]⟩)
      (st := st) (by simp [Layout.zeros, writeBytes_nil])
  rw [List.map_eq_flatMap]; exact run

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

/-- `zeroBytes` writes zeros over its run and changes no slot allocated before it, zeroing a
long run's words in a loop first. -/
public theorem zeroBytes_reaches {alloc after : Alloc} {size dst offset : Nat} {code : Flat.Stmt}
    (lowered : zeroBytes (w / 8) size dst offset alloc = .ok (code, after))
    (ready : ZeroReady alloc st size dst offset) :
    ∃ st' charged,
      alloc.work + charged ≤ after.work ∧
        Reaches ctx code st { st' with cost := st'.cost + charged } ∧
        OnlyFresh alloc
          { st with
            mem := st.mem.writeBytes ((st.frame.slots dst).toNat + offset) (Layout.zeros size) }
          st' := by
  obtain ⟨bits, below, fits, writable⟩ := ready
  have wbPos : 0 < w / 8 := by rcases bits with rfl | rfl <;> decide
  simp only [zeroBytes] at lowered
  split at lowered
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨_, 0, by simp, zeroPieces_reaches bits (fun _ => rfl) fits writable, OnlyFresh.refl _ _⟩
  have haccess : accessOf (w / 8) = pure (if w / 8 = 8 then Flat.Width.w8 else .w4) := by
    rcases bits with rfl | rfl <;> rfl
  rw [haccess] at lowered
  obtain ⟨rfl, rfl⟩ := by
    simpa only [M.bind_ok, freshSlot_ok, wordLoop, addWork_ok, M.pure_ok, and_assoc,
      exists_and_left, exists_eq_left, exists_eq_left', exists_const] using lowered
  have fits :=
    fits
      (by
        simp [unrollLimit] at *; omega);
  let N := alloc.nextSlot; let x := (st.frame.slots dst).toNat
  let c : WordLoop :=
    ⟨w / 8, N + 1, N + 1 + 1, [N],
      .store (if w / 8 = 8 then .w8 else .w4) (.slot N) offset (.imm 0), size / (w / 8)⟩
  let memAt : Nat → Memory := fun n => st.mem.writeBytes (x + offset) (Layout.zeros n)
  let st₂ : Flat.State w := { st with frame := st.frame.set N (st.frame.slots dst) }
  have step :
    ∀ (s : Flat.State w) k cnt,
      s.mem = memAt (w / 8 * k) →
        w / 8 * k + cnt ≤ size →
        s.frame.slots N = BitVec.ofNat w (x + w / 8 * k) →
        Reaches ctx
          (seqs ((pieces (w / 8) cnt).map fun p => .store p.2 (.slot N) (offset + p.1) (.imm 0)))
          s { s with mem := memAt (w / 8 * k + cnt) } :=
    fun s k cnt m hc a => by
    simpa [m, memAt, writeBytes_zeros] using
      zeroPieces_reaches bits (ctx := ctx) (st := s) (base := N) (off := offset) (count := cnt)
        (addr := x + offset + w / 8 * k)
        (fun _ => by
          rw [a, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
        (fun _ => by omega)
        (by
          rw [m]; simpa [memAt, Nat.add_assoc] using writable_within writable hc)
  have ready : c.Ready ctx [] (fun i => memAt (w / 8 * i)) st₂ := by
    refine
      ⟨bits, rfl, show size / (w / 8) < 2 ^ w by rcases bits with rfl | rfl <;> omega,
        by simp [c]; omega, fun i s lt at_ => ?_⟩
    change i < size / (w / 8) at lt
    have hmul : w / 8 * i + w / 8 ≤ size := by
      rcases bits with rfl | rfl <;> simp at lt <;> omega
    have hstep := step s i (w / 8) at_.mem hmul (by simpa [st₂] using at_.addrs N (by simp [c]))
    refine ⟨s.frame, ?_, SameBut.refl _ _⟩
    rcases bits with rfl | rfl <;> simpa [c, seqs, pieces, Nat.mul_add] using hstep
  obtain ⟨st₄, looped, ⟨mem₄, world₄, addrs₄, -, same₄⟩, cost₄⟩ :=
    WordLoop.reaches ready (by simp [st₂, memAt, Layout.zeros, writeBytes_nil])
  have head := Reaches.seqs_cons (ss := [_]) (Reaches.mov st N (.slot dst)) looped
  have tail :=
    step st₄ (size / (w / 8)) (size % (w / 8)) mem₄ (by
      rw [Nat.div_add_mod]; exact Nat.le_refl _)
      (by simpa [c, st₂] using addrs₄ N (by simp [c]))
  have reach :=
    (Reaches.seqs_append head tail).reset (c := st.cost) (d := size / (w / 8))
      (by simpa [st₂] using cost₄)
  rw [Nat.div_add_mod] at reach
  exact
    ⟨{ st₄ with
        mem := memAt size, cost := st.cost },
      size / (w / 8), by simp, reach,
      ⟨fun n lt => by
        rw [same₄.2 n
            (by
              simp [c]; omega)];
        simp [st₂, show n ≠ N by omega], by simp [same₄.1, st₂], by simp [memAt, x], world₄, rfl⟩⟩

end Millipede.Lower.Sim
