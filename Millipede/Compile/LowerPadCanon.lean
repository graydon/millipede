module

public import Millipede.Compile.LowerRefEntry
public import Millipede.Core.PadCanon

@[expose] public section

/-!
# Zeroing padding at an export's exit

A function that a C caller or another module calls may leave a padded struct in memory the caller
lends, as a `&mut` referent or as the result behind the result pointer. The body leaves whatever
bytes its frame held in the padding, so the export ends with stores of zero into the padding
bytes of each such range, after which the range holds the value's encoding (`PadCanon.canon`).

The padding of a shape is at fixed offsets when the shape is built from scalars and structs, and a
sum or an array inside it has no padding (`Shape.padStatic`); the compiler refuses an export that
leaves any other padded value in its caller's memory. `Shape.padBits` marks those offsets, and
`padStores` zeroes them a word at a time. A word that holds only padding gets a store of zero, and
a word that also holds value bytes is loaded, masked and stored back. `RefDef.padExit` is the
stores for every `&mut` referent and the result of a reference function, which the module front
appends to the function's code.

`PadExit.Statement` says what the function with the stores, `refExportCode`, does: what
`lowerRefEntry.Statement` says of the code without them, and each `&mut` referent and the result of
a built type with fixed padding hold the encoding of their values. `padExit` proves it.

Theorem map:
- `padWord_run`, `padBytes_run`, `padWords_run` and `padStores_run` run the stores of one shape as a
  `StoresRun`, which zeroes the flagged addresses (`flagsAt`) and changes no frame slot but `RT`;
  `decodeLE_and` and `zipWith_mask` give the masked word's bytes.
- `RModes.padExit_run` runs the stores of every `&mut` referent from the slots that hold their
  addresses, `RModes.padZ_in` puts every zeroed address in a writable referent, and
  `RModes.outs_pad` gives each referent's bytes after the stores by `rd_of_zeroEff` and
  `PadCanon.zero`.
- `zeroRes_enc` gives a result range's bytes after the stores that zero its padding.
- `padExit_end` runs all the stores from an end of the code without them, and `padExit` joins it to
  `lowerRefEntry`.
-/

namespace Millipede

namespace Flat

/-- The statements `ss` one after another, then `.skip`. -/
def seqAll (ss : List Stmt) : Stmt := ss.foldr .seq .skip

/-- The mask that keeps the bytes of a word whose flag in `bits` is false and clears the others:
the word whose little-endian bytes are `0xFF` at each clear flag and zero at each set one. -/
def keepMask (bits : List Bool) : UInt64 := decodeLE (bits.map fun b => if b then 0 else 0xFF)

/-- The stores that zero the bytes flagged in the eight flags `bits` of the word at `base + off`: a
store of zero when every byte is flagged, a byte load and a word store when all but the first are,
a load, a mask and a store when some are, and nothing when none is. `RT` is the scratch slot. -/
def padWord (base : Operand) (off : Nat) (bits : List Bool) : List Stmt :=
  if bits.all id then [.store .w64 base (UInt64.ofNat off) (.imm 0)]
  else if bits == false :: List.replicate 7 true then
    [.load .w8 RT base (UInt64.ofNat off), .store .w64 base (UInt64.ofNat off) (.slot RT)]
  else if bits.any id then
    [.load .w64 RT base (UInt64.ofNat off), .bin .band RT (.slot RT) (.imm (keepMask bits)),
      .store .w64 base (UInt64.ofNat off) (.slot RT)]
  else []

/-- A store of a zero byte at `base + off` for each flag of `bits` that is set, the first flag at
`off`. -/
def padBytes (base : Operand) : Nat → List Bool → List Stmt
  | _, [] => []
  | off, b :: bs =>
    (if b then [.store .w8 base (UInt64.ofNat off) (.imm 0)] else []) ++ padBytes base (off + 1) bs

/-- The stores that zero the bytes flagged in `bits` from `base + off`: `n` words by `padWord`, then
a byte at a time. -/
def padWords (base : Operand) : Nat → Nat → List Bool → List Stmt
  | 0, off, bits => padBytes base off bits
  | n + 1, off, bits => padWord base off (bits.take 8) ++ padWords base n (off + 8) (bits.drop 8)

/-- The stores that zero the bytes flagged in `bits` from the address in `base`: a word at a
time for each whole word, then a byte at a time for the bytes after the last whole word. -/
def padStores (bits : List Bool) (base : Operand) : List Stmt := padWords base (bits.length / 8) 0 bits

/-- The stores that zero the padding of the `&mut` referents of a reference function whose
parameters from number `j` have the modes `m`. The referent of a parameter with the parameters `ts`
after it has its address in frame slot `FR + ts.length`, as `RModes.refRanges` reads it. -/
def _root_.Millipede.RModes.padExit : {ps os : List Ty} → RModes ps os → List Stmt
  | _, _, .nil => []
  | _, _, .own m => m.padExit
  | _, _, .shr m => m.padExit
  | _, _, .mut (t := t) (ps := ts) m =>
    padStores (Shape.padBits t.data.shape) (.slot (FR + ts.length)) ++ m.padExit

/-- The stores at the exit of reference function `d` that zero the padding of its `&mut` referents
and, when the result goes through the result pointer, which is then in `RA`, of its result. -/
def _root_.Millipede.RefDef.padExit (d : RefDef) : List Stmt :=
  d.modes.padExit ++ (if resPtr d.ret then padStores (Shape.padBits d.ret.data.shape) (.slot RA) else [])

/-- The code of the export of reference function `d`: `refRootCode d`, then the stores that zero
the padding it leaves in its caller's memory. -/
def refExportCode (d : RefDef) : Stmt :=
  if d.padExit.isEmpty then refRootCode d else .seq (refRootCode d) (seqAll d.padExit)

/-! ## The run of the stores -/

section Stores
variable {run : RunSetting} {bl : Blocks}

/-- The statements `xs` run from frame `f` and memory `h` to `f'` and `h'` whatever code follows
them, as `Runs` says of that code. -/
def RunsPre (run : RunSetting) (bl : Blocks) (xs : List Stmt) (f : Frame) (h : Heap) (f' : Frame)
    (h' : Heap) : Prop :=
  ∀ (rest : Stmt) (f₂ : Frame) (h₂ : Heap), Runs run bl rest f' h' f₂ h₂ →
    Runs run bl (xs.foldr .seq rest) f h f₂ h₂

/-- The addresses from `A` whose flag in `bits` is set. -/
def flagsAt (A : Nat) (bits : List Bool) (a : Nat) : Prop := ∃ i, a = A + i ∧ bits[i]?.getD false = true

/-- Memory `h'` is `h` with every address in `Z` set to zero. -/
def ZeroEff (Z : Nat → Prop) (h h' : Heap) : Prop :=
  ∀ a, a < 2 ^ 64 → (Z a → h' (UInt64.ofNat a) = 0) ∧ (¬ Z a → h' (UInt64.ofNat a) = h (UInt64.ofNat a))

/-- The run of stores `xs` that zero the addresses in `Z` and change no frame slot but `RT`, and
when there are none, change nothing. This is proof-only evidence. -/
structure StoresRun (run : RunSetting) (bl : Blocks) (xs : List Stmt) (Z : Nat → Prop) (f : Frame)
    (h : Heap) (f' : Frame) (h' : Heap) : Prop where
  /-- only the scratch slot `RT` changes -/
  frame : ∀ x, x ≠ RT → f' x = f x
  /-- the stores run, whatever follows them -/
  runs : RunsPre run bl xs f h f' h'
  /-- they zero exactly `Z` -/
  zero : ZeroEff Z h h'
  /-- no stores change nothing -/
  empty : xs = [] → f' = f ∧ h' = h

theorem StoresRun.nil {f : Frame} {h : Heap} {Z : Nat → Prop} (hZ : ∀ a, ¬ Z a) :
    StoresRun run bl [] Z f h f h :=
  ⟨fun _ _ => rfl, fun _ _ _ hr => hr, fun a _ => ⟨fun hz => absurd hz (hZ a), fun _ => rfl⟩,
    fun _ => ⟨rfl, rfl⟩⟩

theorem StoresRun.append {xs ys : List Stmt} {Z₁ Z₂ : Nat → Prop} {f f₁ f₂ : Frame} {h h₁ h₂ : Heap}
    (r₁ : StoresRun run bl xs Z₁ f h f₁ h₁) (r₂ : StoresRun run bl ys Z₂ f₁ h₁ f₂ h₂) :
    StoresRun run bl (xs ++ ys) (fun a => Z₁ a ∨ Z₂ a) f h f₂ h₂ where
  frame x hx := (r₂.frame x hx).trans (r₁.frame x hx)
  runs rest f₃ h₃ hr := by rw [List.foldr_append]; exact r₁.runs _ _ _ (r₂.runs _ _ _ hr)
  zero a ha := by
    obtain ⟨z₁, k₁⟩ := r₁.zero a ha; obtain ⟨z₂, k₂⟩ := r₂.zero a ha
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · by_cases h2 : Z₂ a
      · exact z₂ h2
      · rw [k₂ h2]; exact z₁ (hz.resolve_right h2)
    · rw [k₂ fun h2 => hz (Or.inr h2), k₁ fun h1 => hz (Or.inl h1)]
  empty he := by
    obtain ⟨e₁, e₂⟩ := List.append_eq_nil_iff.1 he
    obtain ⟨rf₁, rh₁⟩ := r₁.empty e₁; obtain ⟨rf₂, rh₂⟩ := r₂.empty e₂
    exact ⟨rf₂.trans rf₁, rh₂.trans rh₁⟩

theorem StoresRun.congrZ {xs : List Stmt} {Z Z' : Nat → Prop} {f f' : Frame} {h h' : Heap}
    (r : StoresRun run bl xs Z f h f' h') (hZ : ∀ a, Z a ↔ Z' a) : StoresRun run bl xs Z' f h f' h' :=
  ⟨r.frame, r.runs, fun a ha => by rw [← hZ]; exact r.zero a ha, r.empty⟩

/-- The stores run as a statement. -/
theorem StoresRun.seqAll {xs : List Stmt} {Z : Nat → Prop} {f f' : Frame} {h h' : Heap}
    (r : StoresRun run bl xs Z f h f' h') : Runs run bl (seqAll xs) f h f' h' :=
  r.runs _ _ _ (Runs.skip _ _)

/-- A set flag lies within the flags. -/
theorem getD_flag_lt {bits : List Bool} {i : Nat} (hi : bits[i]?.getD false = true) : i < bits.length :=
  Classical.byContradiction fun hc => by rw [List.getElem?_eq_none (by omega)] at hi; simp at hi

/-- Flags from `A` split at the end of a first part. -/
theorem flagsAt_append (A : Nat) (xs ys : List Bool) (a : Nat) :
    flagsAt A (xs ++ ys) a ↔ flagsAt A xs a ∨ flagsAt (A + xs.length) ys a := by
  constructor
  · rintro ⟨i, rfl, hi⟩
    by_cases hlt : i < xs.length
    · exact Or.inl ⟨i, rfl, by rwa [List.getElem?_append_left hlt] at hi⟩
    · refine Or.inr ⟨i - xs.length, by omega, ?_⟩
      rwa [List.getElem?_append_right (by omega)] at hi
  · rintro (⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩)
    · exact ⟨i, rfl, by rwa [List.getElem?_append_left (getD_flag_lt hi)]⟩
    · exact ⟨xs.length + i, by omega, by rw [List.getElem?_append_right (by omega)]; simpa using hi⟩

/-- A set flag lies within the flags. -/
theorem flagsAt_lt {A : Nat} {bits : List Bool} {a : Nat} (h : flagsAt A bits a) :
    A ≤ a ∧ a < A + bits.length := by
  obtain ⟨i, rfl, hi⟩ := h
  have := getD_flag_lt hi
  omega

/-- No flag set flags no address. -/
theorem flagsAt_false {A : Nat} {bits : List Bool} (h : ∀ b ∈ bits, b = false) (a : Nat) :
    ¬ flagsAt A bits a := by
  rintro ⟨i, -, hi⟩
  cases e : bits[i]? with
  | none => rw [e] at hi; simp at hi
  | some b => rw [e] at hi; simp only [Option.getD_some] at hi; exact absurd (h b (List.mem_of_getElem? e)) (by simp [hi])

/-- Writing back the bytes at `A` with the flagged ones zeroed zeroes exactly the flagged
addresses. -/
theorem ZeroEff.of_wr {h : Heap} {A n : Nat} {bits : List Bool} (hA : A + n ≤ 2 ^ 64)
    (hb : bits.length ≤ n) : ZeroEff (flagsAt A bits) h (wr h A (zeroFlagged bits (rd h A n))) := by
  intro a ha
  have hlen : (zeroFlagged bits (rd h A n)).length = n := by simp
  by_cases hin : A ≤ a ∧ a < A + n
  · -- inside the range the byte is the zeroed byte
    have hr := rd_wr h A (zeroFlagged bits (rd h A n)) (by rw [hlen]; exact hA)
    rw [hlen] at hr
    have hg := rd_getD (wr h A (zeroFlagged bits (rd h A n))) A n (a - A) (by omega)
    rw [hr, show A + (a - A) = a by omega] at hg
    rw [← hg]
    simp only [List.getD_eq_getElem?_getD, zeroFlagged_getD]
    have hg' := rd_getD h A n (a - A) (by omega)
    simp only [List.getD_eq_getElem?_getD] at hg'
    rw [hg', show A + (a - A) = a by omega]
    refine ⟨fun ⟨i, hi, hf⟩ => ?_, fun hn => ?_⟩
    · rw [show a - A = i by omega, hf]; rfl
    · rw [ite_eq_right fun hf => hn ⟨a - A, by omega, hf⟩]
  · -- outside it nothing changes, and no flag lies there
    refine ⟨fun hz => absurd (flagsAt_lt hz) (by omega), fun _ => ?_⟩
    exact wr_out (by rw [hlen]; exact hA) ha (by rw [hlen]; exact hin)

/-- An operand other than the scratch slot `RT` reads the same after `RT` changes. -/
theorem eval_of_ne_RT {base : Operand} (hb : base ≠ .slot RT) {f f' : Frame}
    (hf : ∀ x, x ≠ RT → f' x = f x) : base.eval f' = base.eval f := by
  cases base with
  | slot x => exact hf x fun e => hb (by rw [e])
  | imm _ => rfl

/-- The access at `base + off` lies in the covered range. -/
theorem acc_base {base : Operand} {f : Frame} {A off n : Nat} (hbase : base.eval f = UInt64.ofNat A)
    (hcov : bl.Covers (A + off) (A + off + n)) (hlt : A + off < 2 ^ 64) :
    bl.Covers (base.eval f + UInt64.ofNat off).toNat ((base.eval f + UInt64.ofNat off).toNat + n) := by
  rw [hbase, ofNat_add_ofNat]; exact acc_ofNat hcov hlt

theorem natBytes_decodeLE {ys : List UInt8} (h : ys.length = 8) : natBytes 8 (decodeLE ys).toNat = ys := by
  rw [decodeLE_toNat ys (by omega)]; have := natBytes_natOfBytes ys; rwa [h] at this

theorem and_shift_or (X M : UInt64) (x m : UInt8) :
    ((X <<< 8) ||| x.toUInt64) &&& ((M <<< 8) ||| m.toUInt64) = ((X &&& M) <<< 8) ||| (x &&& m).toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64,
    UInt8.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases h : i < 8 <;> simp [h] <;> grind

/-- The bitwise and of two little-endian words is the word of the bytewise and. -/
theorem decodeLE_and : ∀ (xs ms : List UInt8), xs.length = ms.length →
    decodeLE xs &&& decodeLE ms = decodeLE (List.zipWith (· &&& ·) xs ms)
  | [], [], _ => by simp [decodeLE]
  | x :: xs, m :: ms, h => by
    simp only [decodeLE_cons, List.zipWith_cons_cons]
    rw [and_shift_or, decodeLE_and xs ms (by simpa using h)]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem zipWith_mask : ∀ (xs : List UInt8) (bits : List Bool), xs.length = bits.length →
    List.zipWith (· &&& ·) xs (bits.map fun b => if b then 0 else 0xFF) = zeroFlagged bits xs
  | [], [], _ => rfl
  | x :: xs, b :: bits, h => by
    have h255 : ∀ i < 8, (255#8).getLsbD i = true := by decide
    have hx : x &&& 255 = x := by
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_and, h255 i hi]
    simp only [List.map_cons, List.zipWith_cons_cons, zeroFlagged, zipWith_mask xs bits (by simpa using h)]
    cases b <;> simp [hx]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- The stores of one word zero the flagged bytes of the word at `A + off`. -/
theorem padWord_run {base : Operand} (hRT : base ≠ .slot RT) {f : Frame} {h : Heap} {A off : Nat}
    {bits : List Bool} (hbase : base.eval f = UInt64.ofNat A) (hcov : bl.Covers (A + off) (A + off + 8))
    (hlt : A + off + 8 ≤ 2 ^ 64) (hl : bits.length = 8) :
    ∃ f' h', StoresRun run bl (padWord base off bits) (flagsAt (A + off) bits) f h f' h' := by
  have hacc : ∀ (g : Frame) (w : Width), (∀ x, x ≠ RT → g x = f x) →
      bl.Covers (base.eval g + UInt64.ofNat off).toNat ((base.eval g + UInt64.ofNat off).toNat + w.bytes) :=
    fun g w hg => by
      rw [eval_of_ne_RT hRT hg]
      exact acc_base hbase (hcov.mono (Nat.le_refl _) (by cases w <;> simp [Width.bytes])) (by omega)
  have haddr : base.eval f + UInt64.ofNat off = UInt64.ofNat (A + off) := by rw [hbase, ofNat_add_ofNat]
  -- one store of the word `v` at `A + off` whose bytes are the zeroed bytes
  have hstore : ∀ (g : Frame) (v : Operand), (∀ x, x ≠ RT → g x = f x) →
      natBytes 8 (v.eval g).toNat = zeroFlagged bits (rd h (A + off) 8) →
      Runs run bl (.store .w64 base (UInt64.ofNat off) v) g h g
        (wr h (A + off) (zeroFlagged bits (rd h (A + off) 8))) := fun g v hg hv => by
    refine Runs.congr (Runs.store _ _ _ _ _ _ (hacc g .w64 hg)) rfl ?_
    rw [eval_of_ne_RT hRT hg, haddr, store64_eq, hv]
  have hZ := ZeroEff.of_wr (h := h) (A := A + off) (n := 8) (bits := bits) hlt (by omega)
  unfold padWord
  split
  · -- every byte flagged: a store of zero
    next hall =>
    refine ⟨f, _, fun _ _ => rfl, fun rest f₂ h₂ hr => Runs.seq (hstore f (.imm 0) (fun _ _ => rfl) ?_) hr,
      hZ, fun e => by simp at e⟩
    rw [zeroFlagged_true _ _ (by simpa using hall) (by simp [hl]), rd_length]; simp [natBytes]
  split
  · -- only the first byte kept: a byte load and a word store
    next _ hone =>
    have hb : bits = false :: List.replicate 7 true := by simpa using hone
    let g := f.set RT (h.load .w8 (base.eval f + UInt64.ofNat off))
    have hg : ∀ x, x ≠ RT → g x = f x := fun x hx => Frame.set_ne _ _ hx
    refine ⟨g, _, hg, fun rest f₂ h₂ hr => Runs.seq (Runs.load _ _ _ _ _ _ (hacc f _ fun _ _ => rfl))
      (Runs.seq (hstore g (.slot RT) hg ?_) hr), hZ, fun e => by simp at e⟩
    simp only [eval_slot, g, Frame.set_same, haddr, load8_eq, hb]
    simp only [rd, decodeLE, List.foldr, zeroFlagged, List.replicate, ite_false, ite_true, Bool.false_eq_true]
    generalize h (UInt64.ofNat (A + off)) = b
    rw [show ((0 : UInt64) <<< 8 ||| b.toUInt64) = decodeLE [b] from rfl, decodeLE_toNat _ (by simp)]
    simp [natBytes, natOfBytes, Nat.div_eq_of_lt b.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]
  split
  · -- some bytes flagged: a load, a mask and a store
    let g := f.set RT (h.load .w64 (base.eval f + UInt64.ofNat off))
    let g' := g.set RT ((Operand.slot RT).eval g &&& (Operand.imm (keepMask bits)).eval g)
    have hg' : ∀ x, x ≠ RT → g' x = f x := fun x hx => by
      simp only [g', g]; rw [Frame.set_ne _ _ hx, Frame.set_ne _ _ hx]
    refine ⟨g', _, hg', fun rest f₂ h₂ hr => Runs.seq (Runs.load _ _ _ _ _ _ (hacc f _ fun _ _ => rfl))
      (Runs.seq (Runs.bin _ _ _ _ _ _) (Runs.seq (hstore g' (.slot RT) hg' ?_) hr)), hZ, fun e => by simp at e⟩
    simp only [eval_slot, eval_imm, g', g, Frame.set_same, haddr, load64_eq, keepMask]
    rw [decodeLE_and _ _ (by simp [hl]), natBytes_decodeLE (by simp [hl]), zipWith_mask _ _ (by simp [hl])]
  · -- no byte flagged: nothing
    next hany =>
    refine ⟨f, h, StoresRun.nil fun a => flagsAt_false (by simpa using hany) a⟩

/-- One statement that zeroes `Z` and changes no frame slot but `RT` is such a run of stores. -/
theorem StoresRun.single {x : Stmt} {Z : Nat → Prop} {f f' : Frame} {h h' : Heap}
    (hr : Runs run bl x f h f' h') (hf : ∀ y, y ≠ RT → f' y = f y) (hz : ZeroEff Z h h') :
    StoresRun run bl [x] Z f h f' h' :=
  ⟨hf, fun _ _ _ hr' => Runs.seq hr hr', hz, fun e => by simp at e⟩

/-- The byte stores zero the flagged bytes from `A + off`. -/
theorem padBytes_run {base : Operand} {A : Nat} :
    ∀ (bits : List Bool) (off : Nat) (f : Frame) (h : Heap), base.eval f = UInt64.ofNat A →
      bl.Covers (A + off) (A + off + bits.length) → A + off + bits.length ≤ 2 ^ 64 →
      ∃ f' h', StoresRun run bl (padBytes base off bits) (flagsAt (A + off) bits) f h f' h'
  | [], _, f, h, _, _, _ => ⟨f, h, StoresRun.nil fun _ => flagsAt_false (by simp) _⟩
  | b :: bs, off, f, h, hbase, hcov, hlt => by
    simp only [List.length_cons] at hcov hlt
    -- the first byte, then the rest from the next address
    have hfirst : ∃ h₁, StoresRun run bl (if b then [.store .w8 base (UInt64.ofNat off) (.imm 0)] else [])
        (flagsAt (A + off) [b]) f h f h₁ := by
      cases b
      · exact ⟨h, StoresRun.nil fun _ => flagsAt_false (by simp) _⟩
      · refine ⟨_, StoresRun.single (Runs.congr (Runs.store _ _ _ _ _ _
          (acc_base hbase (hcov.mono (Nat.le_refl _) (by simp [Width.bytes])) (by omega))) rfl rfl)
          (fun _ _ => rfl) ?_⟩
        have hz := ZeroEff.of_wr (h := h) (A := A + off) (n := 1) (bits := [true]) (by omega) (by simp)
        have e : h.store .w8 (base.eval f + UInt64.ofNat off) ((Operand.imm 0).eval f) =
            wr h (A + off) (zeroFlagged [true] (rd h (A + off) 1)) := by
          rw [hbase, ofNat_add_ofNat]; simp [rd, zeroFlagged, wr, Heap.store]
        rw [e]; exact hz
    obtain ⟨h₁, r₁⟩ := hfirst
    obtain ⟨f₂, h₂, r₂⟩ := padBytes_run bs (off + 1) f h₁ hbase
      (hcov.mono (by omega) (by omega)) (by omega)
    refine ⟨f₂, h₂, (r₁.append r₂).congrZ fun a => ?_⟩
    rw [show b :: bs = [b] ++ bs from rfl, flagsAt_append, List.length_singleton, Nat.add_assoc]

/-- The stores of `n` words and then bytes zero the flagged bytes from `A + off`. -/
theorem padWords_run {base : Operand} (hRT : base ≠ .slot RT) {A : Nat} :
    ∀ (n off : Nat) (bits : List Bool) (f : Frame) (h : Heap), bits.length / 8 = n →
      base.eval f = UInt64.ofNat A → bl.Covers (A + off) (A + off + bits.length) →
      A + off + bits.length ≤ 2 ^ 64 →
      ∃ f' h', StoresRun run bl (padWords base n off bits) (flagsAt (A + off) bits) f h f' h'
  | 0, off, bits, f, h, _, hbase, hcov, hlt => padBytes_run bits off f h hbase hcov hlt
  | n + 1, off, bits, f, h, hn, hbase, hcov, hlt => by
    have h8 : 8 ≤ bits.length := by omega
    have ht : (bits.take 8).length = 8 := by simp; omega
    -- the first word, then the rest from the next word
    obtain ⟨f₁, h₁, r₁⟩ := padWord_run (run := run) hRT hbase (hcov.mono (Nat.le_refl _) (by omega))
      (by omega) ht (h := h) (off := off)
    obtain ⟨f₂, h₂, r₂⟩ := padWords_run hRT n (off + 8) (bits.drop 8) f₁ h₁ (by simp; omega)
      ((eval_of_ne_RT hRT r₁.frame).trans hbase) (hcov.mono (by omega) (by simp; omega)) (by simp; omega)
    refine ⟨f₂, h₂, (r₁.append r₂).congrZ fun a => ?_⟩
    conv => rhs; rw [← List.take_append_drop 8 bits]
    rw [flagsAt_append, ht, Nat.add_assoc]

/-- The exit stores of a shape zero its flagged bytes at the address in `base`. -/
theorem padStores_run {base : Operand} (hRT : base ≠ .slot RT) {A : Nat} {bits : List Bool}
    {f : Frame} {h : Heap} (hbase : base.eval f = UInt64.ofNat A) (hcov : bl.Covers A (A + bits.length))
    (hlt : A + bits.length ≤ 2 ^ 64) :
    ∃ f' h', StoresRun run bl (padStores bits base) (flagsAt A bits) f h f' h' := by
  have := padWords_run (run := run) (bl := bl) hRT (bits.length / 8) 0 bits f h rfl hbase
    (by simpa using hcov) (by simpa using hlt)
  simp only [Nat.add_zero] at this; exact this

/-- Flags none of which is set need no stores. -/
theorem padStores_nil {bits : List Bool} (hf : ∀ b ∈ bits, b = false) (base : Operand) :
    padStores bits base = [] := by
  suffices ∀ n off (bits : List Bool), (∀ b ∈ bits, b = false) → bits.length / 8 = n →
      padWords base n off bits = [] from this _ 0 bits hf rfl
  intro n
  induction n with
  | zero =>
    intro off bits hf hn
    induction bits generalizing off with
    | nil => rfl
    | cons b bs ih =>
      have e : padWords base 0 off (b :: bs) = padWords base 0 (off + 1) bs := by
        simp [padWords, padBytes, hf b List.mem_cons_self]
      rw [e]; exact ih _ (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (by simp at hn; omega)
  | succ n ih =>
    intro off bits hf hn
    have ht : bits.take 8 = List.replicate 8 false :=
      List.eq_replicate_iff.2 ⟨by simp; omega, fun b hb => hf b (List.mem_of_mem_take hb)⟩
    simp only [padWords, ht]
    rw [ih _ _ (fun b hb => hf b (List.mem_of_mem_drop hb)) (by simp; omega)]
    simp [padWord]

end Stores

/-- Each `&mut` referent of a built type holds the encoding of the parameter's final value: the
analogue of `RModes.OutsAt` after the exit stores. -/
def _root_.Millipede.RModes.OutsEnc (G : Frame) (h : Heap) (ext : Nat → Option Nat) (j : Nat) :
    {ps os : List Ty} → RModes ps os → (Ty.tup os).carrier → Prop
  | _, _, .nil, _ => True
  | _, _, .own m, vs => m.OutsEnc G h ext (j + 1) vs
  | _, _, .shr m, vs => m.OutsEnc G h ext (j + 1) vs
  | _, _, .mut (t := t) (ps := ts) m, vs =>
    (t.Built → t.data.shape.padStatic = true → ext j = none →
      rd h (G (FR + ts.length)).toNat t.size = Data.encodeBytes vs.1) ∧
      m.OutsEnc G h ext (j + 1) vs.2

/-! ## The exit stores of a reference function -/

/-- A set flag is one of the flags. -/
theorem flagsAt_mem {A : Nat} {bits : List Bool} {a : Nat} (h : flagsAt A bits a) : ∃ b ∈ bits, b = true := by
  obtain ⟨i, -, hi⟩ := h
  cases e : bits[i]? with
  | none => rw [e] at hi; simp at hi
  | some b => rw [e] at hi; exact ⟨b, List.mem_of_getElem? e, hi⟩

/-- Flags none of which is set. -/
theorem flags_false {bits : List Bool} (h : ¬ ∃ b ∈ bits, b = true) : ∀ b ∈ bits, b = false :=
  fun b hb => Bool.eq_false_iff.2 fun e => h ⟨b, hb, e⟩

/-- The memory `h'` that zeroes `Z` holds at `A` the bytes of `h` with the flags of `bits` zeroed,
when `Z` meets the range from `A` exactly at those flags. -/
theorem rd_of_zeroEff {Z : Nat → Prop} {h h' : Heap} {A n : Nat} {bits : List Bool} (hz : ZeroEff Z h h')
    (hZ : ∀ a, InR A n a → (Z a ↔ flagsAt A bits a)) (hA : A + n ≤ 2 ^ 64) :
    rd h' A n = zeroFlagged bits (rd h A n) := by
  refine rd_of_getD (by simp) fun i hi => ?_
  have hg := rd_getD h A n i hi
  rw [List.getD_eq_getElem?_getD] at hg
  rw [List.getD_eq_getElem?_getD, zeroFlagged_getD, hg]
  have hiff : flagsAt A bits (A + i) ↔ bits[i]?.getD false = true :=
    ⟨fun ⟨i', e, hf⟩ => by rwa [show i = i' by omega], fun hf => ⟨i, rfl, hf⟩⟩
  obtain ⟨z, k⟩ := hz (A + i) (by omega)
  have hin : InR A n (A + i) := by unfold InR; omega
  by_cases hf : bits[i]?.getD false = true
  · simp only [hf, ↓reduceIte]; exact z ((hZ _ hin).2 (hiff.2 hf))
  · simp only [hf, ↓reduceIte, Bool.false_eq_true]; exact k fun hz' => hf (hiff.1 ((hZ _ hin).1 hz'))

/-- Each `&mut` parameter whose type flags a padding byte is a whole value of a built type whose
padding lies at fixed offsets, counted from parameter number `j` with the extents `ext`. -/
def _root_.Millipede.RModes.PadOk (ext : Nat → Option Nat) (j : Nat) :
    {ps os : List Ty} → RModes ps os → Prop
  | _, _, .nil => True
  | _, _, .own m => m.PadOk ext (j + 1)
  | _, _, .shr m => m.PadOk ext (j + 1)
  | _, _, .mut (t := t) m =>
    ((∃ b ∈ Shape.padBits t.data.shape, b = true) →
      t.Built ∧ t.data.shape.padStatic = true ∧ ext j = none) ∧ m.PadOk ext (j + 1)

/-- The addresses that the exit stores of the `&mut` referents zero, with the referents' addresses
in frame `G`. -/
def _root_.Millipede.RModes.padZ (G : Frame) : {ps os : List Ty} → RModes ps os → Nat → Prop
  | _, _, .nil => fun _ => False
  | _, _, .own m => m.padZ G
  | _, _, .shr m => m.padZ G
  | _, _, .mut (t := t) (ps := ts) m => fun a =>
    flagsAt (G (FR + ts.length)).toNat (Shape.padBits t.data.shape) a ∨ m.padZ G a

/-- The exit stores of a reference function `d` keep what its code establishes: each padded `&mut`
referent is a whole value of a built type with padding at fixed offsets, and so is a padded result
through the result pointer. This is proof-only evidence. -/
structure PadExitOk (d : RefDef) (ext : Nat → Option Nat) : Prop where
  /-- each padded `&mut` referent is a whole value of a built type with fixed padding -/
  refs : d.modes.PadOk ext 0
  /-- a padded result through the result pointer is of a built type with fixed padding -/
  ret : resPtr d.ret = true → (∃ b ∈ Shape.padBits d.ret.data.shape, b = true) →
    d.ret.Built ∧ d.ret.data.shape.padStatic = true

/-- A slot of a referent's address is not the scratch slot. -/
theorem _root_.Millipede.RModes.mutSlot_ne_RT {ps os : List Ty} (m : RModes ps os) {x : Nat}
    (hx : x ∈ m.mutSlots) : x ≠ RT := fun e => by
  have := RModes.mutSlots_ge m x hx; simp only [RT, FR] at e this; omega

/-- The exit stores of the `&mut` referents run from a frame that holds the referents' addresses in
frame `G`, when every padded referent is a whole value and lies in a covered range. -/
theorem _root_.Millipede.RModes.padExit_run {run : RunSetting} {bl : Blocks} {G : Frame}
    {ext : Nat → Option Nat} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (f : Frame) (h : Heap),
      (∀ x ∈ m.mutSlots, f x = G x) → m.PadOk ext j →
      (∀ a n, (a, n, true) ∈ m.refRanges G ext j → bl.Covers a (a + n) ∧ a + n ≤ 2 ^ 64) →
      ∃ f' h', StoresRun run bl m.padExit (m.padZ G) f h f' h'
  | _, _, .nil, _, f, h, _, _, _ => ⟨f, h, StoresRun.nil fun _ h => h⟩
  | _, _, .own m, j, f, h, hf, hok, hcov => m.padExit_run (j + 1) f h hf hok hcov
  | _, _, .shr m, j, f, h, hf, hok, hcov =>
    m.padExit_run (j + 1) f h hf hok fun a n hm => hcov a n (List.mem_cons_of_mem _ hm)
  | _, _, .mut (t := t) (ps := ts) m, j, f, h, hf, hok, hcov => by
    simp only [RModes.mutSlots, List.mem_cons, forall_eq_or_imp] at hf
    -- the referent's own stores, which there are only when it is padded
    have hhead : ∃ f₁ h₁, StoresRun run bl (padStores (Shape.padBits t.data.shape) (.slot (FR + ts.length)))
        (flagsAt (G (FR + ts.length)).toNat (Shape.padBits t.data.shape)) f h f₁ h₁ := by
      by_cases hfl : ∃ b ∈ Shape.padBits t.data.shape, b = true
      · have hext := (hok.1 hfl).2.2
        obtain ⟨hc, hl⟩ := hcov _ _ List.mem_cons_self
        simp only [viewBytes, hext, SI.sz_mk_none] at hc hl
        exact padStores_run (fun e => by injection e with e; simp only [RT, FR] at e; omega) (by simp only [eval_slot]; rw [hf.1, UInt64.ofNat_toNat])
          (by rwa [Shape.padBits_length]) (by rwa [Shape.padBits_length])
      · rw [padStores_nil (flags_false hfl)]; exact ⟨f, h, StoresRun.nil (flagsAt_false (flags_false hfl))⟩
    obtain ⟨f₁, h₁, r₁⟩ := hhead
    obtain ⟨f₂, h₂, r₂⟩ := m.padExit_run (j + 1) f₁ h₁
      (fun x hx => by rw [r₁.frame x (m.mutSlot_ne_RT hx), hf.2 x hx]) hok.2
      (fun a n hm => hcov a n (List.mem_cons_of_mem _ hm))
    exact ⟨f₂, h₂, r₁.append r₂⟩

/-- An address that the referents' stores zero lies in a writable range of a referent. -/
theorem _root_.Millipede.RModes.padZ_in {G : Frame} {ext : Nat → Option Nat} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j a : Nat), m.PadOk ext j → m.padZ G a →
      ∃ b n, (b, n, true) ∈ m.refRanges G ext j ∧ InR b n a
  | _, _, .nil, _, _, _, ha => ha.elim
  | _, _, .own m, j, a, hok, ha => m.padZ_in (j + 1) a hok ha
  | _, _, .shr m, j, a, hok, ha => by
    obtain ⟨b, n, hm, hi⟩ := m.padZ_in (j + 1) a hok ha
    exact ⟨b, n, List.mem_cons_of_mem _ hm, hi⟩
  | _, _, .mut (t := t) (ps := ts) m, j, a, hok, ha => by
    rcases ha with ha | ha
    · have hext := (hok.1 (flagsAt_mem ha)).2.2
      have := flagsAt_lt ha
      rw [Shape.padBits_length] at this
      exact ⟨_, _, List.mem_cons_self, by simp only [viewBytes, hext, SI.sz_mk_none, InR]; exact this⟩
    · obtain ⟨b, n, hm, hi⟩ := m.padZ_in (j + 1) a hok.2 ha
      exact ⟨b, n, List.mem_cons_of_mem _ hm, hi⟩

/-- Zeroing the referents' flagged bytes, and other addresses `Zo` outside their writable ranges,
keeps the final values of the `&mut` parameters in their referents and leaves the encoding of each
whole one of a built type with fixed padding. The referents' writable ranges are apart. -/
theorem _root_.Millipede.RModes.outs_pad {G : Frame} {ext : Nat → Option Nat} {h h' : Heap} :
    ∀ {ps os : List Ty} (m : RModes ps os) (j : Nat) (vs : (Ty.tup os).carrier) (Zo : Nat → Prop),
      m.OutsAt G h ext j vs → m.PadOk ext j →
      (m.refRanges G ext j).Pairwise (fun x y => (x.2.2 || y.2.2) = true → Disj x.1 x.2.1 y.1 y.2.1) →
      (∀ a, Zo a → ∀ b n, (b, n, true) ∈ m.refRanges G ext j → ¬ InR b n a) →
      (∀ b n w, (b, n, w) ∈ m.refRanges G ext j → b + n ≤ 2 ^ 64) →
      ZeroEff (fun a => m.padZ G a ∨ Zo a) h h' →
      m.OutsAt G h' ext j vs ∧ m.OutsEnc G h' ext j vs
  | _, _, .nil, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | _, _, .own m, j, vs, Zo, ho, hok, hp, hzo, hb, hz => m.outs_pad (j + 1) vs Zo ho hok hp hzo hb hz
  | _, _, .shr m, j, vs, Zo, ho, hok, hp, hzo, hb, hz =>
    m.outs_pad (j + 1) vs Zo ho hok (List.pairwise_cons.1 hp).2
      (fun a ha b n hm => hzo a ha b n (List.mem_cons_of_mem _ hm))
      (fun b n w hm => hb b n w (List.mem_cons_of_mem _ hm)) hz
  | _, _, .mut (t := t) (ps := ts) m, j, vs, Zo, ho, hok, hp, hzo, hb, hz => by
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.1 hp
    -- the rest, with the head's flags among the addresses outside the rest's ranges
    have hrest := m.outs_pad (j + 1) vs.2
      (fun a => flagsAt (G (FR + ts.length)).toNat (Shape.padBits t.data.shape) a ∨ Zo a) ho.2 hok.2 htl
      (fun a ha b n hm hin => by
        rcases ha with ha | ha
        · have hext := (hok.1 (flagsAt_mem ha)).2.2
          have hd := hhd _ hm (by simp)
          have := flagsAt_lt ha
          rw [Shape.padBits_length] at this
          simp only [viewBytes, hext, SI.sz_mk_none] at hd
          unfold Disj at hd; unfold InR at hin; simp only [Ty.size] at hd; omega
        · exact hzo a ha b n (List.mem_cons_of_mem _ hm) hin)
      (fun b n w hm => hb b n w (List.mem_cons_of_mem _ hm))
      (fun a ha => by
        have := hz a ha
        simp only [RModes.padZ, or_assoc, or_left_comm] at this ⊢
        exact this)
    -- the head's range meets the zeroed addresses exactly at its flags
    have hZh : ∀ a, InR (G (FR + ts.length)).toNat (viewBytes t (ext j)) a →
        (((flagsAt (G (FR + ts.length)).toNat (Shape.padBits t.data.shape) a ∨ m.padZ G a) ∨ Zo a) ↔
          flagsAt (G (FR + ts.length)).toNat (Shape.padBits t.data.shape) a) := fun a hin => by
      refine ⟨fun hz' => ?_, fun hf => Or.inl (Or.inl hf)⟩
      rcases hz' with (hf | hm) | hzo'
      · exact hf
      · obtain ⟨b, n, hbn, hi⟩ := m.padZ_in (j + 1) a hok.2 hm
        have hd := hhd _ hbn (by simp)
        simp only at hd; unfold Disj at hd; unfold InR at hin hi; omega
      · exact absurd hin (hzo a hzo' _ _ List.mem_cons_self)
    have hrd := rd_of_zeroEff hz hZh (hb _ _ _ List.mem_cons_self)
    obtain ⟨B, hB, hrB⟩ := ho.1
    have hBl : B.length = t.size := Data.reprBytes_length hB
    by_cases hfl : ∃ b ∈ Shape.padBits t.data.shape, b = true
    · -- a padded referent holds the encoding after its stores
      obtain ⟨hbt, hst, hext⟩ := hok.1 hfl
      have hvb : viewBytes t (ext j) = t.size := by simp [hext, viewBytes]
      have henc : rd h' (G (FR + ts.length)).toNat t.size = Data.encodeBytes vs.1 := by
        rw [← hvb, hrd, hrB, hvb, List.take_of_length_le (by omega)]
        exact PadCanon.zero hbt hst _ _ hB
      refine ⟨⟨⟨_, Data.reprBytes_encode _, ?_⟩, hrest.1⟩, ⟨fun _ _ _ => henc, hrest.2⟩⟩
      rw [hvb, henc, List.take_of_length_le (by rw [Data.encodeBytes_length]; exact Nat.le_refl _)]
    · -- an unpadded referent keeps its bytes
      have hsame : rd h' (G (FR + ts.length)).toNat (viewBytes t (ext j)) =
          rd h (G (FR + ts.length)).toNat (viewBytes t (ext j)) := by
        rw [hrd, zeroFlagged_false _ _ (flags_false hfl)]
      refine ⟨⟨⟨B, hB, by rw [hsame]; exact hrB⟩, hrest.1⟩, ⟨fun hbt hst hext => ?_, hrest.2⟩⟩
      have hvb : viewBytes t (ext j) = t.size := by simp [hext, viewBytes]
      rw [← hvb, hsame, hrB, hvb, List.take_of_length_le (by omega), ← PadCanon.zero hbt hst _ _ hB,
        zeroFlagged_false _ _ (flags_false hfl)]

/-- The export code of a reference function with the exit stores, `refExportCode d`, does what
`lowerRefEntry.Statement` says of `refRootCode d` when the stores can run (`PadExitOk`), and moreover
leaves the encoding of its value in each whole `&mut` referent of a built type with padding at fixed
offsets, and in the result range when the result type is such a type. `padExit` proves it. -/
def PadExit.Statement : Prop :=
  ∀ (run : RunSetting) (d : RefDef) (start : Start) (lent : List Block) (ext : Nat → Option Nat)
    (env : Env d.params) (G : Frame) (w : World) (k : List Kont) (c : Nat),
    RefRootEntry run d start lent ext env G w → PadExitOk d ext →
    let out := d.body.exec run.oracle .nil run.costModel .nil (Hb.of !d.outs.isEmpty) env w
    ReachLG run ⟨refExportCode d, k, G, start.heap, w, c, Blocks.lending start lent⟩ fun s' =>
      s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧
          (refWordRet d.ret = true → WordsRel d.ret out.val.1 s'.frame RX) ∧
          (resPtr d.ret = true → s'.frame RA = G FR ∧
            Data.reprBytes out.val.1 (rd s'.mem (G FR).toNat d.ret.size) ∧
            (d.ret.Built → d.ret.data.shape.padStatic = true →
              rd s'.mem (G FR).toNat d.ret.size = Data.encodeBytes out.val.1)) ∧
          d.modes.OutsAt (d.argFrame G) s'.mem ext 0 out.val.2 ∧
          d.modes.OutsEnc (d.argFrame G) s'.mem ext 0 out.val.2 ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
            s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent))

/-- A range at `A` that represents `v` of type `t` before stores that zero, among its bytes, exactly
those that `Shape.padBits` flags still represents `v` after them, and holds `v`'s encoding when `t`
is built with padding at fixed offsets, provided a flagged byte means that `t` is such a type. With
a flag, `PadCanon.zero` gives the encoding; without one, the stores leave the range unchanged. -/
theorem zeroRes_enc {t : Ty} {v : t.carrier} {Z : Nat → Prop} {m m' : Heap} {A : Nat}
    (hz : ZeroEff Z m m') (hZr : ∀ a, InR A t.size a → (Z a ↔ flagsAt A (Shape.padBits t.data.shape) a))
    (hA : A + t.size ≤ 2 ^ 64) (hrep : Data.reprBytes v (rd m A t.size))
    (ok : (∃ b ∈ Shape.padBits t.data.shape, b = true) → t.Built ∧ t.data.shape.padStatic = true) :
    Data.reprBytes v (rd m' A t.size) ∧
      (t.Built → t.data.shape.padStatic = true → rd m' A t.size = Data.encodeBytes v) := by
  have hrd := rd_of_zeroEff hz hZr hA
  by_cases hfl : ∃ b ∈ Shape.padBits t.data.shape, b = true
  · obtain ⟨hbt, hst⟩ := ok hfl
    have henc : rd m' A t.size = Data.encodeBytes v := by rw [hrd]; exact PadCanon.zero hbt hst _ _ hrep
    exact ⟨henc ▸ Data.reprBytes_encode _, fun _ _ => henc⟩
  · have hsame : rd m' A t.size = rd m A t.size := by rw [hrd, zeroFlagged_false _ _ (flags_false hfl)]
    refine ⟨hsame ▸ hrep, fun hbt hst => ?_⟩
    rw [hsame, ← PadCanon.zero hbt hst _ _ hrep, zeroFlagged_false _ _ (flags_false hfl)]

/-- The exit stores of a reference function run from the end of its code and leave the encoding of
each padded `&mut` referent and result. From an end with frame `F` and memory `m` that holds what
`lowerRefEntry.Statement` says, the stores zero exactly the flagged bytes of the referents and the
result range, which lie in writable lent ranges apart from each other. Each padded range then holds
its value's encoding (`PadCanon.zero`), every unpadded one keeps its bytes, and every byte outside
the writable ranges is unchanged. -/
theorem padExit_end {run : RunSetting} {d : RefDef} {start : Start} {lent : List Block}
    {ext : Nat → Option Nat} {env : Env d.params} {G : Frame} {w : World}
    (E : RefRootEntry run d start lent ext env G w) (ok : PadExitOk d ext)
    {v : (Ty.pair d.ret (.tup d.outs)).carrier} {F : Frame} {m : Heap} {bl : Blocks}
    (hpost : (refWordRet d.ret = true → WordsRel d.ret v.1 F RX) ∧
      (resPtr d.ret = true → F RA = G FR ∧ Data.reprBytes v.1 (rd m (G FR).toNat d.ret.size)) ∧
      d.modes.OutsAt (d.argFrame G) m ext 0 v.2 ∧
      (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
        (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
        m (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
      bl.lent = lent ∧ ∀ x ∈ d.modes.mutSlots, F x = d.argFrame G x) :
    ∃ f' m', StoresRun run bl d.padExit (fun a => d.modes.padZ (d.argFrame G) a ∨
        (resPtr d.ret = true ∧ flagsAt (G FR).toNat (Shape.padBits d.ret.data.shape) a)) F m f' m' ∧
      (refWordRet d.ret = true → WordsRel d.ret v.1 f' RX) ∧
      (resPtr d.ret = true → f' RA = G FR ∧ Data.reprBytes v.1 (rd m' (G FR).toNat d.ret.size) ∧
        (d.ret.Built → d.ret.data.shape.padStatic = true →
          rd m' (G FR).toNat d.ret.size = Data.encodeBytes v.1)) ∧
      d.modes.OutsAt (d.argFrame G) m' ext 0 v.2 ∧ d.modes.OutsEnc (d.argFrame G) m' ext 0 v.2 ∧
      (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
        (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
        m' (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) := by
  obtain ⟨hW, hP, hO, hK, hln, hS⟩ := hpost
  -- every lent range is covered by `bl` and ends below `2^64`, and the writable ones are apart
  have hcovL : ∀ a n mm, (a, n, mm) ∈ d.lentRanges G ext → bl.Covers a (a + n) ∧ a + n ≤ 2 ^ 64 :=
    fun a n mm hm => by
      obtain ⟨blk, hb, h1, h2⟩ := E.covers a n mm hm
      exact ⟨⟨blk, List.mem_append_right _ (by rw [hln]; exact hb), h1, h2⟩, (E.lentIn hm).1.le E.sep⟩
  have hap := List.pairwise_append.1 E.mutApart
  have hresM : ∀ (hrp : resPtr d.ret = true), ((G FR).toNat, d.ret.size, true) ∈ d.resRange G := fun hrp => by
    simp [RefDef.resRange, hrp]
  -- the referents' stores, then the result's
  obtain ⟨f₁, m₁, r₁⟩ := d.modes.padExit_run (run := run) (bl := bl) 0 F m hS ok.refs
    fun a n hm => hcovL a n true (List.mem_append_left _ hm)
  have hres : ∃ f' m', StoresRun run bl
      (if resPtr d.ret then padStores (Shape.padBits d.ret.data.shape) (.slot RA) else [])
      (fun a => resPtr d.ret = true ∧ flagsAt (G FR).toNat (Shape.padBits d.ret.data.shape) a) f₁ m₁ f' m' := by
    by_cases hrp : resPtr d.ret = true
    · obtain ⟨hc, hl⟩ := hcovL _ _ true (List.mem_append_right _ (hresM hrp))
      obtain ⟨f', m', r⟩ := padStores_run (run := run) (base := .slot RA) (bits := Shape.padBits d.ret.data.shape)
        (by decide) (f := f₁) (h := m₁)
        (by simp only [eval_slot]; rw [r₁.frame RA (by decide), (hP hrp).1, UInt64.ofNat_toNat])
        (by rwa [Shape.padBits_length]) (by rwa [Shape.padBits_length])
      exact ⟨f', m', by simp only [hrp]; exact r.congrZ fun a => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
    · exact ⟨f₁, m₁, by simp only [hrp, ↓reduceIte, Bool.false_eq_true]; exact StoresRun.nil fun a ha => by simp_all⟩
  obtain ⟨f', m', r₂⟩ := hres
  have r := r₁.append r₂
  -- every zeroed address lies in a writable lent range
  have hZin : ∀ a, (d.modes.padZ (d.argFrame G) a ∨
      (resPtr d.ret = true ∧ flagsAt (G FR).toNat (Shape.padBits d.ret.data.shape) a)) →
      ∃ b n, (b, n, true) ∈ d.lentRanges G ext ∧ InR b n a := fun a ha => by
    rcases ha with ha | ⟨hrp, ha⟩
    · obtain ⟨b, n, hm, hi⟩ := d.modes.padZ_in 0 a ok.refs ha
      exact ⟨b, n, List.mem_append_left _ hm, hi⟩
    · have := flagsAt_lt ha
      rw [Shape.padBits_length] at this
      exact ⟨_, _, List.mem_append_right _ (hresM hrp), this⟩
  -- the referents, apart from the result range
  have hout := d.modes.outs_pad 0 v.2 _ hO ok.refs hap.1
    (fun a ⟨hrp, hf⟩ b n hm hin => by
      have hd := hap.2.2 _ hm _ (hresM hrp) (by simp)
      have := flagsAt_lt hf
      rw [Shape.padBits_length] at this
      have hsz : d.ret.size = (Data.shape d.ret.carrier).size := rfl
      simp only at hd; unfold Disj at hd; unfold InR at hin; omega)
    (fun b n mm hm => (hcovL b n mm (List.mem_append_left _ hm)).2) r.zero
  refine ⟨f', m', r, fun hwr => (hW hwr).congr fun x h1 _ => r.frame x (by intro e; subst e; exact absurd h1 (by decide)),
    fun hrp => ?_, ?_, ?_, fun a ha hroot hmut => ?_⟩
  · -- the result range meets the zeroed addresses exactly at its flags
    obtain ⟨hRA, hrep⟩ := hP hrp
    have hZr : ∀ a, InR (G FR).toNat d.ret.size a → ((d.modes.padZ (d.argFrame G) a ∨
        (resPtr d.ret = true ∧ flagsAt (G FR).toNat (Shape.padBits d.ret.data.shape) a)) ↔
        flagsAt (G FR).toNat (Shape.padBits d.ret.data.shape) a) := fun a hin => by
      refine ⟨fun hz => ?_, fun hf => Or.inr ⟨hrp, hf⟩⟩
      rcases hz with hz | ⟨-, hf⟩
      · obtain ⟨b, n, hm, hi⟩ := d.modes.padZ_in 0 a ok.refs hz
        have hd := hap.2.2 _ hm _ (hresM hrp) (by simp)
        simp only at hd; unfold Disj at hd; unfold InR at hin hi; omega
      · exact hf
    exact ⟨(r.frame RA (by decide)).trans hRA, zeroRes_enc r.zero hZr
      (hcovL _ _ true (List.mem_append_right _ (hresM hrp))).2 hrep (ok.ret hrp)⟩
  · exact hout.1
  · exact hout.2
  · -- a byte outside the writable ranges is not zeroed
    obtain ⟨-, hk⟩ := r.zero a (ha.lt64 E.sep)
    rw [hk fun hz => by obtain ⟨b, n, hm, hi⟩ := hZin a hz; exact hmut b n hm hi]
    exact hK a ha hroot hmut
/-- `PadExit.Statement` holds. The code of the reference function runs by `lowerRefEntry`, and
the exit stores after it by `padExit_end`; when there are none, `padExit_end`'s stores change
nothing, and the end of the code is the end. -/
theorem padExit : PadExit.Statement := by
  intro run d start lent ext env G w k c E ok
  dsimp only
  by_cases he : d.padExit.isEmpty = true
  · -- no stores: the end of the reference function's code
    simp only [refExportCode, he, ↓reduceIte]
    refine (lowerRefEntry run d start lent ext env G w k c E).mono fun s' ⟨hwd, hcl, hrest⟩ =>
      ⟨hwd, hcl, hrest.imp_right fun ⟨hsk, hk, hW, hP, hO, hK, hln, hS⟩ => ?_⟩
    obtain ⟨f', m', r, hW', hP', hO', hE', hK'⟩ := padExit_end E ok (bl := s'.blocks) ⟨hW, hP, hO, hK, hln, hS⟩
    obtain ⟨rf, rm⟩ := r.empty (List.isEmpty_iff.1 he)
    subst rf rm
    exact ⟨hsk, hk, hW', hP', hO', hE', hK', hln⟩
  · -- the code, then the stores from its end
    simp only [refExportCode, he, ↓reduceIte, Bool.false_eq_true]
    refine ReachLG.step' E.notHalted ?_
    simp only [exec1]
    refine (lowerRefEntry run d start lent ext env G w (.seq (seqAll d.padExit) :: k) c E).bind
      fun s' ⟨hwd, hcl, hrest⟩ => ?_
    rcases hrest with hh | ⟨hsk, hk, hW, hP, hO, hK, hln, hS⟩
    · exact ReachLG.refl ⟨hwd, hcl, Or.inl hh⟩
    obtain ⟨f', m', r, hW', hP', hO', hE', hK'⟩ := padExit_end E ok (bl := s'.blocks) ⟨hW, hP, hO, hK, hln, hS⟩
    obtain ⟨cur, kont, fr, mem, wo, cl, bls⟩ := s'
    simp only at hsk hk hwd hcl hln r
    subst hsk hk
    cases hw' : wo.halted
    · refine ReachLG.step' hw' ?_
      simp only [exec1]
      refine (r.seqAll.run bls rfl rfl rfl k wo cl hw').mono fun s'' e => ?_
      subst e
      exact ⟨hwd, hcl, Or.inr ⟨rfl, rfl, hW', hP', hO', hE', hK', hln⟩⟩
    · exact ReachLG.refl ⟨hwd, hcl, Or.inl (by rw [← hwd]; exact hw')⟩

end Flat

end Millipede
