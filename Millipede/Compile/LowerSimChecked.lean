module

public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of checked arithmetic

`checked_sim` proves that a checked operation simulates. Its code computes the operation's word
and whether the result does not fit, by `compute_add`, `compute_sub` and `compute_mul`, then
writes zeros over the `Result`'s sixteen bytes, and then either the tag of `err` or the tag of
`ok` and the word, by `checked_tail`, where `writeBytes_inside` joins those writes into one write
of the `Result`'s encoding, which is what `Stored` asks.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A write inside bytes just written replaces part of them. -/
theorem writeBytes_inside (mem : Memory) (addr k : Nat) (outer inner : List UInt8)
    (inside : k + inner.length ≤ outer.length) :
    (mem.writeBytes addr outer).writeBytes (addr + k) inner =
      mem.writeBytes addr (outer.take k ++ inner ++ outer.drop (k + inner.length)) := by
  simp only [Memory.writeBytes, Memory.mk.injEq, and_true]
  funext a
  simp only [List.length_append, List.length_take, List.length_drop, List.getD_eq_getElem?_getD]
  have len : min k outer.length + inner.length + (outer.length - (k + inner.length)) =
      outer.length := by omega
  rw [len]
  by_cases mid : addr + k ≤ a ∧ a < addr + k + inner.length
  · have whole : addr ≤ a ∧ a < addr + outer.length := by omega
    simp only [mid, whole, and_self, ↓reduceIte]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_take, show min k outer.length = k by omega]
    congr 2; omega
  · simp only [mid, ↓reduceIte]
    by_cases whole : addr ≤ a ∧ a < addr + outer.length
    · simp only [whole, and_self, ↓reduceIte]
      by_cases low : a < addr + k
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_append, List.length_take, show min k outer.length = k by omega,
          List.getElem?_drop]
        congr 2; omega
    · simp only [whole, ↓reduceIte]

/-- What the code that computes a checked operation leaves: the operation's word in slot `r` and
whether it does not fit, nonzero exactly when it does not, in slot `bad`, with every slot below `r`
and memory kept. This is proof-only evidence. -/
structure Computed (r bad : Nat) (fst fst' : Flat.State 64) (res : Val) (ty : Scalar) : Prop where
  /-- the slots below `r` are kept -/
  slots : ∀ j, j < r → fst'.frame.slots j = fst.frame.slots j
  /-- the data block's address is kept -/
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  /-- memory, events and cost are kept -/
  rest : fst'.mem = fst.mem ∧ fst'.world = fst.world ∧ fst'.cost = fst.cost
  /-- the result and the test -/
  result : (∃ n, res = .ok (.scalar ty n) ∧ fst'.frame.slots bad = 0 ∧
      fst'.frame.slots r = BitVec.ofNat 64 n) ∨ (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

/-- The unsigned comparison of two words below `2 ^ 64` compares their numbers. -/
theorem ult_word (p q : Nat) (hp : p < 2 ^ 64) (hq : q < 2 ^ 64) :
    Flat.BinOp.eval .ult (BitVec.ofNat 64 p) (BitVec.ofNat 64 q) = if p < q then 1 else 0 := by
  simp [Flat.BinOp.eval, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

/-- An operand whose slot is below `r` keeps its word when a slot from `r` on is set. -/
theorem Operand.eval_set_above {a : Flat.Operand} {r k : Nat} (below : ∀ j, a = .slot j → j < r)
    (le : r ≤ k) (frame : Flat.Frame 64) (v : Word 64) :
    a.eval (frame.set k v) = a.eval frame := by
  cases a with
  | imm _ => rfl
  | slot j => have := below j rfl; simp [Flat.Operand.eval, show j ≠ k by omega]

/-- The operands of a checked operation: their words, slots below `r`, and numbers below
`2 ^ 64`. This is proof-only evidence. -/
structure CheckedOperands (fst : Flat.State 64) (a b : Flat.Operand) (x y r : Nat) : Prop where
  /-- the first operand's word -/
  ha : a.eval fst.frame = BitVec.ofNat 64 x
  /-- the second operand's word -/
  hb : b.eval fst.frame = BitVec.ofNat 64 y
  /-- the first operand's slot is below `r` -/
  aBelow : ∀ j, a = .slot j → j < r
  /-- the second operand's slot is below `r` -/
  bBelow : ∀ j, b = .slot j → j < r
  /-- the first number fits a word -/
  hx : x < 2 ^ 64
  /-- the second number fits a word -/
  hy : y < 2 ^ 64

/-- Code that writes slots from `r` on keeps every slot below `r` and all but the frame. -/
theorem computed_of_sets {fst : Flat.State 64} {r bad : Nat} {res : Val} {ty : Scalar}
    {frame : Flat.Frame 64} (slots : ∀ j, j < r → frame.slots j = fst.frame.slots j)
    (dataAddr : frame.dataAddr = fst.frame.dataAddr)
    (result : (∃ n, res = .ok (.scalar ty n) ∧ frame.slots bad = 0 ∧
      frame.slots r = BitVec.ofNat 64 n) ∨ (res = .err .unit ∧ frame.slots bad ≠ 0)) :
    Computed r bad fst { fst with frame } res ty :=
  ⟨slots, dataAddr, ⟨rfl, rfl, rfl⟩, result⟩

/-- A checked addition, subtraction or multiplication of numbers that fit its type gives `ok` of
the exact result when it fits and `err ()` otherwise. -/
theorem checked_apply {width : Width} {op : CheckedOp} {ty : Scalar} {x y : Nat} {res : Val}
    (h : op.apply width ty x y = some res) (hx : x < ty.size width) :
    ∃ exact, (exact < ty.size width ∧ res = .ok (.scalar ty exact) ∨
      ty.size width ≤ exact ∧ res = .err .unit) ∧
      (op = .add → exact = x + y) ∧ (op = .mul → exact = x * y) ∧
      (op = .sub → (y ≤ x ∧ exact = x - y ∨ x < y ∧ res = .err .unit)) := by
  simp only [CheckedOp.apply] at h
  split at h
  · cases op <;> simp only [Option.some.injEq] at h <;> subst h
    · exact ⟨x + y, by split <;> simp_all <;> omega, fun _ => rfl, nofun, nofun⟩
    · by_cases le : y ≤ x
      · exact ⟨x - y, .inl ⟨by omega, by simp [le]⟩, nofun, nofun, fun _ => .inl ⟨le, rfl⟩⟩
      · refine ⟨ty.size width, .inr ⟨Nat.le_refl _, by simp [le]⟩, nofun, nofun,
          fun _ => .inr ⟨by omega, by simp [le]⟩⟩
    · exact ⟨x * y, by split <;> simp_all <;> omega, nofun, fun _ => rfl, nofun⟩
  · cases h

/-- What the code of each checked operation needs: the operands' words, numbers below the
type's size, `bad` just after `r`, and a type of a whole word or of at most a byte. This is
proof-only evidence. -/
structure ComputeReady (width : Width) (fst : Flat.State 64) (a b : Flat.Operand) (x y r bad : Nat)
    (ty : Scalar) : Prop where
  /-- the operands -/
  ops : CheckedOperands fst a b x y r
  /-- `bad` is the slot after `r` -/
  bad : bad = r + 1
  /-- the first number is of the type -/
  hx : x < ty.size width
  /-- the second number is of the type -/
  hy : y < ty.size width
  /-- the type is a whole word or at most a byte -/
  size : ty.size width = 2 ^ 64 ∨ ty.size width ≤ 256

/-- The code of a checked addition leaves the sum and whether it does not fit. A word's sum does
not fit exactly when it wraps below the first operand, and a byte's sum, which cannot wrap, when it
is above the largest byte. -/
theorem compute_add {width : Width} {ctx : Flat.Ctx 64} {fst : Flat.State 64} {a b : Flat.Operand}
    {x y r bad : Nat} {ty : Scalar} {res : Val} (ready : ComputeReady width fst a b x y r bad ty)
    (h : CheckedOp.apply width .add ty x y = some res) :
    ∃ fst', Reaches ctx (seqs [.bin r .add a b,
        if ty.size width - 1 + 1 = 2 ^ 64 then .bin bad .ult (.slot r) a
        else .bin bad .ult (.imm (ty.size width - 1)) (.slot r)]) fst fst' ∧
      Computed r bad fst fst' res ty := by
  obtain ⟨⟨ha, hb, aBelow, -, hx64, hy64⟩, rfl, hx, hy, size⟩ := ready
  obtain ⟨exact, cases, sum, -, -⟩ := checked_apply h hx
  have exact_eq := sum rfl
  subst exact_eq
  have first := Reaches.bin (ctx := ctx) fst r .add a b
  rw [ha, hb] at first
  simp only [Flat.BinOp.eval, BitVec.ofNat_add_ofNat] at first
  let fst₁ : Flat.State 64 := { fst with frame := fst.frame.set r (BitVec.ofNat 64 (x + y)) }
  have ha₁ : a.eval fst₁.frame = BitVec.ofNat 64 x := by
    rw [Operand.eval_set_above aBelow (Nat.le_refl _)]; exact ha
  have keep : ∀ j, j < r → ∀ v w, ((fst.frame.set r v).set (r + 1) w).slots j = fst.frame.slots j :=
    fun j lt v w => by simp [show j ≠ r by omega, show j ≠ r + 1 by omega]
  split
  · next whole =>
    have whole' : ty.size width = 2 ^ 64 := by omega
    have second := Reaches.bin (ctx := ctx) fst₁ (r + 1) .ult (.slot r) a
    rw [ha₁] at second
    simp only [fst₁, Operand.eval_slot, Frame.set_slots, ↓reduceIte] at second
    refine ⟨_, Reaches.seqs_cons first second, computed_of_sets (fun j lt => keep j lt _ _) rfl ?_⟩
    simp only [Frame.set_slots, ↓reduceIte, show r ≠ r + 1 by omega]
    rw [show BitVec.ofNat 64 (x + y) = BitVec.ofNat 64 ((x + y) % 2 ^ 64) by
      apply BitVec.eq_of_toNat_eq; simp, ult_word _ _ (Nat.mod_lt _ (by decide)) hx64]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x + y, rfl, ?_, by apply BitVec.eq_of_toNat_eq; simp⟩
      rw [Nat.mod_eq_of_lt (by omega)]; simp
    · refine .inr ⟨rfl, ?_⟩
      rw [show (x + y) % 2 ^ 64 = x + y - 2 ^ 64 by omega]
      simp [show x + y - 2 ^ 64 < x by omega]
  · next small =>
    have byte : ty.size width ≤ 256 := by omega
    have second := Reaches.bin (ctx := ctx) fst₁ (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)
    simp only [fst₁, Operand.eval_slot, Operand.eval_imm, Frame.set_slots, ↓reduceIte] at second
    refine ⟨_, Reaches.seqs_cons first second, computed_of_sets (fun j lt => keep j lt _ _) rfl ?_⟩
    simp only [Frame.set_slots, ↓reduceIte, show r ≠ r + 1 by omega]
    rw [ult_word _ _ (by omega) (by omega)]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · exact .inl ⟨x + y, rfl, by simp [show ¬(ty.size width - 1 < x + y) by omega], rfl⟩
    · exact .inr ⟨rfl, by simp [show ty.size width - 1 < x + y by omega]⟩

/-- The code of a checked subtraction leaves the difference and whether the second operand is
larger, which is when it does not fit. -/
theorem compute_sub {width : Width} {ctx : Flat.Ctx 64} {fst : Flat.State 64} {a b : Flat.Operand}
    {x y r bad : Nat} {ty : Scalar} {res : Val} (ready : ComputeReady width fst a b x y r bad ty)
    (h : CheckedOp.apply width .sub ty x y = some res) :
    ∃ fst', Reaches ctx (seqs [.bin r .sub a b, .bin bad .ult a b]) fst fst' ∧
      Computed r bad fst fst' res ty := by
  obtain ⟨⟨ha, hb, aBelow, bBelow, hx64, hy64⟩, rfl, hx, hy, -⟩ := ready
  obtain ⟨exact, cases, -, -, diff⟩ := checked_apply h hx
  have first := Reaches.bin (ctx := ctx) fst r .sub a b
  rw [ha, hb] at first
  simp only [Flat.BinOp.eval] at first
  let diffWord : Word 64 := BitVec.ofNat 64 x - BitVec.ofNat 64 y
  have second := Reaches.bin (ctx := ctx) { fst with frame := fst.frame.set r diffWord }
    (r + 1) .ult a b
  simp only [Operand.eval_set_above aBelow (Nat.le_refl r), Operand.eval_set_above bBelow (Nat.le_refl r),
    ha, hb, ult_word _ _ hx64 hy64] at second
  refine ⟨_, Reaches.seqs_cons first second, computed_of_sets (fun j lt => by
    simp [show j ≠ r by omega, show j ≠ r + 1 by omega]) rfl ?_⟩
  simp only [Frame.set_slots, ↓reduceIte, show r ≠ r + 1 by omega]
  rcases diff rfl with ⟨le, rfl⟩ | ⟨lt, rfl⟩
  · rcases cases with ⟨-, rfl⟩ | ⟨ge, rfl⟩
    · refine .inl ⟨x - y, rfl, by simp [show ¬x < y by omega], ?_⟩
      simp only [diffWord]
      rw [ofNat_sub x y hx64 hy64]
      apply BitVec.eq_of_toNat_eq; simp; omega
    · omega
  · exact .inr ⟨rfl, by simp [lt]⟩

/-- The code of a checked multiplication leaves the product and whether it does not fit. For a
word, the product does not fit exactly when the first operand is not zero and dividing the
wrapped product by it does not give back the second. -/
theorem compute_mul {width : Width} {ctx : Flat.Ctx 64} {fst : Flat.State 64} {a b : Flat.Operand}
    {x y r bad : Nat} {ty : Scalar} {res : Val} (ready : ComputeReady width fst a b x y r bad ty)
    (h : CheckedOp.apply width .mul ty x y = some res) :
    ∃ fst', Reaches ctx (if ty.size width - 1 + 1 = 2 ^ 64 then
        seqs [.bin r .mul a b, .bin (r + 2) .udiv (.slot r) a, .bin bad .ne (.slot (r + 2)) b,
          .bin (r + 3) .ne a (.imm 0), .bin bad .band (.slot bad) (.slot (r + 3))]
      else seqs [.bin r .mul a b, .bin bad .ult (.imm (ty.size width - 1)) (.slot r)]) fst fst' ∧
      Computed r bad fst fst' res ty := by
  obtain ⟨⟨ha, hb, aBelow, bBelow, hx64, hy64⟩, rfl, hx, hy, size⟩ := ready
  obtain ⟨exact, cases, -, prod, -⟩ := checked_apply h hx
  have exact_eq := prod rfl
  subst exact_eq
  have first := Reaches.bin (ctx := ctx) fst r .mul a b
  rw [ha, hb] at first
  simp only [Flat.BinOp.eval, BitVec.ofNat_mul_ofNat] at first
  have aKeep := fun k (le : r ≤ k) frame v => Operand.eval_set_above (frame := frame) (v := v) aBelow le
  have bKeep := fun k (le : r ≤ k) frame v => Operand.eval_set_above (frame := frame) (v := v) bBelow le
  split
  · next whole =>
    have whole' : ty.size width = 2 ^ 64 := by omega
    -- the wrapped product, its quotient by the first operand, and the two tests
    let R : Word 64 := BitVec.ofNat 64 (x * y)
    let Q : Word 64 := if BitVec.ofNat 64 x = 0 then 0 else R / BitVec.ofNat 64 x
    let B₁ : Word 64 := if Q = BitVec.ofNat 64 y then 0 else 1
    let NZ : Word 64 := if BitVec.ofNat 64 x = 0 then 0 else 1
    let f₁ := fst.frame.set r R
    let f₂ := f₁.set (r + 2) Q
    let f₃ := f₂.set (r + 1) B₁
    let f₄ := f₃.set (r + 3) NZ
    have s₂ := Reaches.bin (ctx := ctx) { fst with frame := f₁ } (r + 2) .udiv (.slot r) a
    have s₃ := Reaches.bin (ctx := ctx) { fst with frame := f₂ } (r + 1) .ne (.slot (r + 2)) b
    have s₄ := Reaches.bin (ctx := ctx) { fst with frame := f₃ } (r + 3) .ne a (.imm 0)
    have s₅ := Reaches.bin (ctx := ctx) { fst with frame := f₄ } (r + 1) .band (.slot (r + 1))
      (.slot (r + 3))
    have e₂ : Flat.BinOp.eval .udiv ((Flat.Operand.slot r).eval f₁) (a.eval f₁) = Q := by
      simp only [f₁, Operand.eval_slot, Frame.set_slots, ↓reduceIte, aKeep r (Nat.le_refl _), ha,
        Flat.BinOp.eval, Q]
    have e₃ : Flat.BinOp.eval .ne ((Flat.Operand.slot (r + 2)).eval f₂) (b.eval f₂) = B₁ := by
      simp only [f₂, f₁, Operand.eval_slot, Frame.set_slots, ↓reduceIte,
        bKeep (r + 2) (by omega), bKeep r (Nat.le_refl _), hb, Flat.BinOp.eval, B₁]
    have e₄ : Flat.BinOp.eval .ne (a.eval f₃) ((Flat.Operand.imm 0).eval f₃) = NZ := by
      simp only [f₃, f₂, f₁, Operand.eval_imm, aKeep (r + 1) (by omega), aKeep (r + 2) (by omega),
        aKeep r (Nat.le_refl _), ha, Flat.BinOp.eval, NZ]
      rfl
    have e₅ : Flat.BinOp.eval .band ((Flat.Operand.slot (r + 1)).eval f₄)
        ((Flat.Operand.slot (r + 3)).eval f₄) = B₁ &&& NZ := by
      simp [f₄, f₃, Flat.BinOp.eval, show r + 1 ≠ r + 3 by omega]
    rw [e₂] at s₂; rw [e₃] at s₃; rw [e₄] at s₄; rw [e₅] at s₅
    refine ⟨_, Reaches.seqs_cons first (Reaches.seqs_cons s₂ (Reaches.seqs_cons s₃
      (Reaches.seqs_cons s₄ s₅))), computed_of_sets (fun j lt => by
        simp [f₄, f₃, f₂, f₁, show j ≠ r by omega, show j ≠ r + 1 by omega,
          show j ≠ r + 2 by omega, show j ≠ r + 3 by omega]) rfl ?_⟩
    have rSlot : f₄.slots r = R := by
      simp [f₄, f₃, f₂, f₁, show r ≠ r + 1 by omega, show r ≠ r + 2 by omega,
        show r ≠ r + 3 by omega]
    simp only [Frame.set_slots, show r ≠ r + 1 by omega, rSlot, ↓reduceIte]
    have xWord : BitVec.ofNat 64 x = 0 ↔ x = 0 := by
      constructor
      · intro h; have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hx64] using this
      · intro h; subst h; rfl
    by_cases zero : x = 0
    · subst zero
      rcases cases with ⟨lt, rfl⟩ | ⟨ge, -⟩
      · exact .inl ⟨0 * y, rfl, by simp [NZ], rfl⟩
      · simp at ge; omega
    · have xNe : ¬BitVec.ofNat 64 x = 0 := mt xWord.1 zero
      have nz : NZ = 1 := by simp only [NZ, xNe, ↓reduceIte]
      have small : x * y % 2 ^ 64 / x < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self (x * y % 2 ^ 64) x) (Nat.mod_lt _ (by decide))
      have q : Q = BitVec.ofNat 64 (x * y % 2 ^ 64 / x) := by
        simp only [Q, xNe, ↓reduceIte, R]
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt small]
      rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
      · have back : x * y % 2 ^ 64 / x = y := by
          rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)]
        refine .inl ⟨x * y, rfl, ?_, rfl⟩
        simp [B₁, q, back, nz]
      · refine .inr ⟨rfl, ?_⟩
        have ne : x * y % 2 ^ 64 / x ≠ y := by
          intro eq
          have le := Nat.div_mul_le_self (x * y % 2 ^ 64) x
          rw [eq, Nat.mul_comm y x] at le
          have lt := Nat.mod_lt (x * y) (show 0 < 2 ^ 64 by decide)
          omega
        have neWord : ¬BitVec.ofNat 64 (x * y % 2 ^ 64 / x) = BitVec.ofNat 64 y := fun h =>
          ne ((ofNat_eq_iff _ _ small hy64).1 h)
        simp [B₁, q, neWord, nz]
  · next small =>
    have byte : ty.size width ≤ 256 := by omega
    have xy : x * y < 2 ^ 16 := by
      have := Nat.mul_lt_mul_of_lt_of_le (show x < 256 by omega) (show y ≤ 256 by omega) (by omega)
      omega
    let fst₁ : Flat.State 64 := { fst with frame := fst.frame.set r (BitVec.ofNat 64 (x * y)) }
    have second := Reaches.bin (ctx := ctx) fst₁ (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)
    simp only [fst₁, Operand.eval_slot, Operand.eval_imm, Frame.set_slots, ↓reduceIte,
      ult_word _ _ (show ty.size width - 1 < 2 ^ 64 by omega) (show x * y < 2 ^ 64 by omega)] at second
    refine ⟨_, Reaches.seqs_cons first second, computed_of_sets (fun j lt => by
      simp [show j ≠ r by omega, show j ≠ r + 1 by omega]) rfl ?_⟩
    simp only [Frame.set_slots, ↓reduceIte, show r ≠ r + 1 by omega]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · exact .inl ⟨x * y, rfl, by simp [show ¬(ty.size width - 1 < x * y) by omega], rfl⟩
    · exact .inr ⟨rfl, by simp [show ty.size width - 1 < x * y by omega]⟩

/-- The bytes of zero are zeros. -/
theorem natBytes_zero (count : Nat) : Memory.natBytes 0 count = Layout.zeros count := by
  simp [Memory.natBytes, Layout.zeros, List.map_const']

/-- A store of a word at a slot's address plus an offset that does not wrap writes the low bytes
of the word's number there. -/
theorem Reaches.storeAt {ctx : Flat.Ctx 64} {st : Flat.State 64} {acc : Flat.Width} {a o : Nat}
    {src : Flat.Operand} (fits : (st.frame.slots a).toNat + o < 2 ^ 64)
    (writable : st.mem.writable ((st.frame.slots a).toNat + o) acc.bytes = true) :
    Reaches ctx (.store acc (.slot a) o src) st
      { st with mem := st.mem.writeNat ((st.frame.slots a).toNat + o) acc.bytes (src.eval st.frame).toNat } :=
  Reaches.store (effectiveAddr_ofNat fits rfl) writable

/-- A conditional whose condition is zero runs its else branch. -/
theorem Reaches.ite_false {w : Nat} {ctx : Flat.Ctx w} {cond : Flat.Operand} {a b : Flat.Stmt}
    {st st' : Flat.State w} (zero : cond.eval st.frame = 0) (h : Reaches ctx b st st') :
    Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by simp only [Flat.exec, zero, ↓reduceIte]; exact e⟩

/-- What the code after the computation of a checked operation leaves: it writes zeros over the
`Result`'s sixteen bytes, then the tag of `err`, or the tag of `ok` and the word, so memory holds
the `Result`'s encoding. -/
theorem checked_tail {width : Width} (wbits : width.bits = 64) {homeOf : Path → Option PathHome}
    {ctx : Flat.Ctx 64} {fst : Flat.State 64} {ty : Scalar} {res : Val} {r bad addr off : Nat}
    {acc : Flat.Width} (accBytes : acc.bytes = ty.bytes width) (word : ty.bytes width = 8 ∨ ty.bytes width = 1)
    (result : (∃ n, res = .ok (.scalar ty n) ∧ n < ty.size width ∧ fst.frame.slots bad = 0 ∧
      fst.frame.slots r = BitVec.ofNat 64 n) ∨ (res = .err .unit ∧ fst.frame.slots bad ≠ 0))
    (fits : (fst.frame.slots addr).toNat + off + 16 ≤ 2 ^ 64)
    (writable : fst.mem.writable ((fst.frame.slots addr).toNat + off) 16 = true) :
    ∃ enc, Ty.encodeIn width homeOf (.result .unit (.scalar ty)) res = some enc ∧
      Reaches ctx (seqs [seqs [.store .w8 (.slot addr) (off + 0) (.imm 0),
          .store .w8 (.slot addr) (off + 8) (.imm 0)],
        .ite (.slot bad) (.store .w8 (.slot addr) off (.imm 1))
          (seqs [.store .w8 (.slot addr) off (.imm 0), .store acc (.slot addr) (off + 8) (.slot r)])])
        fst { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  generalize hbase : (fst.frame.slots addr).toNat = base at fits writable
  have w₀ : fst.mem.writable (base + off) 8 = true := by
    simpa using writable_within writable (start := 0) (len := 8) (by omega)
  have w₈ : fst.mem.writable (base + off + 8) 8 = true := writable_within writable (by omega)
  have wk : fst.mem.writable (base + off + 8) acc.bytes = true :=
    writable_within writable (start := 8) (len := acc.bytes) (by rw [accBytes]; omega)
  -- the zeros
  have z₁ := Reaches.storeAt (ctx := ctx) (st := fst) (acc := .w8) (o := off + 0) (src := .imm 0)
    (by rw [hbase]; omega) (by rw [hbase]; exact w₀)
  have z₂ := Reaches.storeAt (ctx := ctx)
    (st := { fst with mem := fst.mem.writeNat (base + off) 8 0 })
    (acc := .w8) (o := off + 8) (src := .imm 0) (by rw [hbase]; omega)
    (by rw [hbase]; exact w₈)
  simp only [hbase, Nat.add_zero, Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod,
    Flat.Width.bytes] at z₁ z₂
  -- the zeros are one write of sixteen zero bytes
  have len8 : ∀ n, (Memory.natBytes n 8).length = 8 := fun n => by simp
  have zeroed : (fst.mem.writeNat (base + off) 8 0).writeNat (base + (off + 8)) 8 0 =
      fst.mem.writeBytes (base + off) (Memory.natBytes 0 8 ++ Memory.natBytes 0 8) := by
    simp only [Memory.writeNat]
    rw [← Nat.add_assoc, ← writeBytes_append, len8]
  rw [zeroed] at z₂
  have zs := Reaches.seqs_cons (ss := [_]) z₁ z₂
  let Z : Flat.State 64 := { fst with
    mem := fst.mem.writeBytes (base + off) (Memory.natBytes 0 8 ++ Memory.natBytes 0 8) }
  have tag : ∀ t, (fst.mem.writeBytes (base + off) (Memory.natBytes 0 8 ++
      Memory.natBytes 0 8)).writeNat (base + off) 8 t =
      fst.mem.writeBytes (base + off) (Memory.natBytes t 8 ++ Memory.natBytes 0 8) := fun t => by
    have := writeBytes_inside fst.mem (base + off) 0 (Memory.natBytes 0 8 ++ Memory.natBytes 0 8)
      (Memory.natBytes t 8) (by simp)
    simp only [Nat.add_zero, List.take_zero, List.nil_append, len8] at this
    simp only [Memory.writeNat, this]
    simp
  have tagAt : ∀ t, Reaches ctx (.store .w8 (.slot addr) off (.imm t)) Z
      { Z with mem := Z.mem.writeNat (base + off) 8 (t % 2 ^ 64) } := fun t => by
    have := Reaches.storeAt (ctx := ctx) (st := Z) (acc := .w8) (o := off) (src := .imm t)
      (show (fst.frame.slots addr).toNat + off < 2 ^ 64 by rw [hbase]; omega)
      (show (fst.mem.writeBytes _ _).writable _ _ = true by
        simp only [writable_writeBytes]; rw [hbase]; exact w₀)
    simpa [Z, hbase, Flat.Width.bytes] using this
  -- the shape of the `Result`: a tag word, then the payload at offset 8, sixteen bytes in all
  have pay : Layout.payloadOffset width (TyList.shapes width
      (.cons (.scalar ty) (.cons .unit .nil))) = 8 := by
    cases ty <;> simp [Layout.payloadOffset, TyList.shapes, Ty.shape, Layout.maxAlign, Scalar.bytes,
      Width.bytes, wbits, Layout.roundUp]
  have size : (Layout.enumShape width (TyList.shapes width
      (.cons (.scalar ty) (.cons .unit .nil)))).size = 16 := by
    cases ty <;> simp [Layout.enumShape, Layout.payloadOffset, TyList.shapes, Ty.shape,
      Layout.maxAlign, Layout.maxSize, Scalar.bytes, Width.bytes, wbits, Layout.roundUp]
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, wbits]
  have kle : ty.bytes width ≤ 8 := by rcases word with h | h <;> omega
  rcases result with ⟨n, rfl, nlt, badZ, rW⟩ | ⟨rfl, badNe⟩
  · -- `ok`: the tag 0, then the word's bytes at offset 8
    have nSmall : n < 2 ^ 64 := Nat.lt_of_lt_of_le nlt (by
      cases ty <;> simp [Scalar.size, wbits])
    have t₀ := tagAt 0
    have t₁ := Reaches.storeAt (ctx := ctx)
      (st := { Z with mem := Z.mem.writeNat (base + off) 8 (0 % 2 ^ 64) }) (acc := acc)
      (o := off + 8) (src := .slot r)
      (show (fst.frame.slots addr).toNat + (off + 8) < 2 ^ 64 by rw [hbase]; omega)
      (show ((fst.mem.writeBytes (base + off) (Memory.natBytes 0 8 ++ Memory.natBytes 0 8)).writeNat
          (base + off) 8 (0 % 2 ^ 64)).writable ((fst.frame.slots addr).toNat + (off + 8))
          acc.bytes = true by
        simp only [Memory.writeNat, writable_writeBytes]; rw [hbase, ← Nat.add_assoc]; exact wk)
    simp only [Z, Operand.eval_slot, rW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nSmall, hbase,
      accBytes, Nat.zero_mod, tag 0] at t₁ t₀
    refine ⟨Memory.natBytes 0 8 ++ Memory.natBytes n (ty.bytes width) ++
      Layout.zeros (8 - ty.bytes width), ?_, ?_⟩
    · simp only [Ty.encodeIn, Ty.encode, nlt, and_self, ↓reduceIte, Option.map_some,
        TyList.encodeAtIn, Layout.enumBytes, pay, size, wbits, bytes8]
      simp [Memory.natBytes_length, Layout.zeros]
    · have last := writeBytes_inside fst.mem (base + off) 8
        (Memory.natBytes 0 8 ++ Memory.natBytes 0 8) (Memory.natBytes n (ty.bytes width))
        (by simp; omega)
      simp only [Memory.writeNat, ← Nat.add_assoc] at t₁
      rw [last] at t₁
      have rest : (Memory.natBytes 0 8 ++ Memory.natBytes 0 8).drop (8 + ty.bytes width) =
          Layout.zeros (8 - ty.bytes width) := by
        rcases word with h | h <;> rw [h] <;> decide
      simp only [List.take_left' (len8 0), Memory.natBytes_length, rest] at t₁
      exact Reaches.seqs_cons zs (Reaches.ite_false (by simpa using badZ)
        (Reaches.seqs_cons t₀ t₁))
  · -- `err`: the tag 1
    have t₀ := tagAt 1
    simp only [Z, tag, Nat.one_mod] at t₀
    refine ⟨Memory.natBytes 1 8 ++ Memory.natBytes 0 8, ?_, ?_⟩
    · simp only [Ty.encodeIn, TyList.encodeAtIn, ↓reduceIte, Option.map_some, Layout.enumBytes,
        pay, size, bytes8]
      rw [natBytes_zero]; simp [wbits, Layout.zeros]
    · exact Reaches.seqs_cons zs (Reaches.ite_true (by simpa using badNe) t₀)

/-- The checker gives a checked operation the type `Result () ty`, for a type with arithmetic. -/
theorem typed_checked {ctx : Check.Ctx} {op : CheckedOp} {s : Scalar} {lhs rhs : Atom}
    {ty : Option Ty} (h : Check.typeOf ctx (.checked op s lhs rhs) = .ok ty) :
    ty = some (.result .unit (.scalar s)) := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨-, -, -, -, rest⟩ := h
  split at rest
  · simpa [pure, Except.pure] using rest.symm
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at rest

/-- A `Result` of a scalar takes sixteen bytes on a 64-bit target. -/
theorem result_size {valid : 64 = 32 ∨ 64 = 64} (ty : Scalar) :
    Ty.size ⟨64, valid⟩ (.result .unit (.scalar ty)) = 16 := by
  cases ty <;> simp [Ty.size, Ty.shape, TyList.shapes, Layout.enumShape, Layout.payloadOffset,
    Layout.maxAlign, Layout.maxSize, Layout.roundUp, Scalar.bytes, Width.bytes]

/-- The payload of a `Result` of a scalar starts at offset 8 on a 64-bit target. -/
theorem result_payload {valid : 64 = 32 ∨ 64 = 64} (ty : Scalar) :
    Layout.payloadOffset ⟨64, valid⟩ (TyList.shapes ⟨64, valid⟩
      (.cons (.scalar ty) (.cons .unit .nil))) = 8 := by
  cases ty <;> simp [Layout.payloadOffset, TyList.shapes, Ty.shape, Layout.maxAlign, Scalar.bytes,
    Width.bytes, Layout.roundUp]


/-- A checked operation simulates: the operands' code leaves their words, the computation leaves
the result's word and whether it does not fit, and the code after it writes the `Result`'s
encoding at the destination, which `stored_finish` turns into the operation's finish. -/
theorem checked_sim (width : Width) (op : CheckedOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.checked op ty lhs rhs) := by
  obtain ⟨wb, valid⟩ := width
  intro run low chk target st fst out before eval
  have bits : wb = 64 := before.inv.runOk.bits
  subst bits
  have lowered := before.lowered
  simp only [lowerExp, M.bind_ok] at lowered
  obtain ⟨⟨c₁, a⟩, m₁, h₁, ⟨c₂, b⟩, m₂, h₂, rest⟩ := lowered
  have chkTy := typed_checked before.typed
  have coreWidth := before.inv.runOk.coreWidth
  have hw := before.inv.scopeWidth
  simp only [Exp.eval, coreWidth] at eval
  cases hx : lhs.evalScalar ⟨64, valid⟩ st.cells ty with
  | none => simp [hx] at eval
  | some x =>
  cases hy : rhs.evalScalar ⟨64, valid⟩ st.cells ty with
  | none => simp [hx, hy] at eval
  | some y =>
  simp only [hx, hy, Option.map_eq_some_iff] at eval
  obtain ⟨res, applied, rfl⟩ := eval
  have start := before.start chkTy
  have vx := Atom.evalScalar_eval hx
  have vy := Atom.evalScalar_eval hy
  have ltx := start.inv.atom_lt vx
  have lty := start.inv.atom_lt vy
  obtain ⟨fst₂, reach, reach₂, operands⟩ := operands_reach start.inv h₁ h₂ vx vy
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := grows_atomOperand _ _ _ _ _ h₂
  have resNotUnit : Ty.result .unit (.scalar ty) = .unit → res = .unit := by simp
  cases hd : low.dest with
  | none =>
    rw [hd] at rest
    simp only [M.pure_ok] at rest
    obtain ⟨code, after⟩ := rest
    have g₃ : Alloc.Grows m₂ low.after := after ▸ Alloc.Grows.refl _
    obtain ⟨ready, pre⟩ := start.prefixed operands.fresh (g₁.trans g₂) g₃
    rw [hd] at ready pre
    have finish := (stored_finish ready (OnlyFresh.refl m₂ fst₂) resNotUnit).after pre
    rw [← code, chkTy]
    exact finish_after_tick reach₂ finish
  | slot n | pair n =>
    rw [hd] at rest
    simp only [memDest, M.bind_ok] at rest
    obtain ⟨_, _, h, -⟩ := rest
    simp at h
  | mem addr off =>
    rw [hd] at rest
    simp only [memDest, M.pure_ok, M.bind_ok, freshSlot_ok, hw, result_size, result_payload] at rest
    obtain ⟨_, _, ⟨rfl, rfl⟩, r, a₃, ⟨rfl, rfl⟩, bad, a₄, ⟨rfl, rfl⟩, rest⟩ := rest
    have pieces16 : pieces 16 = [(0, .w8), (8, .w8)] := by decide
    have dest₀ := start.dest
    rw [hd] at dest₀
    have addrBelow : addr < m₂.nextSlot := Nat.lt_of_lt_of_le
      (dest₀.reads addr (by simp [destReads])) (g₁.trans g₂).slots
    have bound : ∀ n, res = .ok (.scalar ty n) → n < ty.size ⟨64, valid⟩ := fun n h => by
      obtain ⟨exact, cases, -⟩ := checked_apply applied ltx
      rcases cases with ⟨lt, rfl⟩ | ⟨-, rfl⟩
      · simp only [Val.ok, Val.enum.injEq, Val.scalar.injEq, true_and] at h; omega
      · simp [Val.ok, Val.err] at h
    -- what every operation's code does after its computation
    have finishMem : ∀ (comp : Flat.Stmt) (acc : Flat.Width), acc.bytes = ty.bytes ⟨64, valid⟩ →
        low.code = seqs [.tick 1, c₁, c₂, comp,
          seqs [.store .w8 (.slot addr) (off + 0) (.imm 0), .store .w8 (.slot addr) (off + 8) (.imm 0)],
          .ite (.slot (m₂.nextSlot + 1)) (.store .w8 (.slot addr) off (.imm 1))
            (seqs [.store .w8 (.slot addr) off (.imm 0),
              .store acc (.slot addr) (off + 8) (.slot m₂.nextSlot)])] →
        Alloc.Grows m₂ low.after →
        (∃ fst₃, Reaches run.flat comp fst₂ fst₃ ∧ Computed m₂.nextSlot (m₂.nextSlot + 1) fst₂ fst₃ res ty) →
        ∃ fuel, Finish run low.scope low.before chk.ty (.mem addr off) target fst
          (Outcome.value res st.tick) (Flat.exec run.flat fuel low.code fst) := by
      intro comp acc accBytes code gAfter ⟨fst₃, compReach, computed⟩
      obtain ⟨ready, pre⟩ := start.prefixed operands.fresh (g₁.trans g₂) gAfter
      rw [hd] at ready pre
      obtain ⟨fits, writable⟩ := DestOk.room ready (by rw [result_size]; decide)
      rw [result_size] at fits writable
      have addrSame := computed.slots addr addrBelow
      obtain ⟨memSame, worldSame, costSame⟩ := computed.rest
      have word : ty.bytes ⟨64, valid⟩ = 8 ∨ ty.bytes ⟨64, valid⟩ = 1 := by
        cases ty <;> simp [Scalar.bytes, Width.bytes]
      obtain ⟨enc, encOk, tail⟩ := checked_tail (homeOf := homeIn run low.scope) (width := ⟨64, valid⟩)
        rfl (ctx := run.flat) (fst := fst₃) (r := m₂.nextSlot) (bad := m₂.nextSlot + 1)
        (addr := addr) (off := off) accBytes word
        (by rcases computed.result with ⟨n, hres, z, rw⟩ | h
            · exact .inl ⟨n, hres, bound n hres, z, rw⟩
            · exact .inr h)
        (by rw [addrSame]; exact fits) (by rw [addrSame, memSame]; exact writable)
      have eff : effectiveAddr (fst₂.frame.slots addr) off = (fst₂.frame.slots addr).toNat + off :=
        effectiveAddr_ofNat (by omega) rfl
      have stored : Stored (homeIn run low.scope) m₂ (.result .unit (.scalar ty)) res fst₂
          { fst₃ with mem := fst₃.mem.writeBytes ((fst₃.frame.slots addr).toNat + off) enc }
          (.mem addr off) :=
        ⟨enc, encOk, ⟨fun j lt => computed.slots j lt, computed.dataAddr,
          by simp only [eff, addrSame, memSame], worldSame, costSame⟩⟩
      have finish := (stored_finish ready stored resNotUnit).after pre
      rw [chkTy, code]
      exact finish_after_tick (reach _ _ (compReach.seq tail)) finish
    have computeReady : ComputeReady ⟨64, valid⟩ fst₂ a b x y m₂.nextSlot (m₂.nextSlot + 1) ty :=
      { ops := ⟨operands.first, operands.second,
          fun j h => Nat.lt_of_lt_of_le (atomOperand_below start.inv (h ▸ h₁)) g₂.slots,
          fun j h => atomOperand_below (start.inv.realloc (start.inv.allocated.grow g₁)) (h ▸ h₂),
          Nat.lt_of_lt_of_le ltx (Scalar.size_le_64 rfl ty),
          Nat.lt_of_lt_of_le lty (Scalar.size_le_64 rfl ty)⟩
        bad := rfl, hx := ltx, hy := lty
        size := by cases ty <;> simp [Scalar.size] }
    have growsTwo : ∀ n after, { m₂ with nextSlot := m₂.nextSlot + n } = after →
        Alloc.Grows m₂ after := fun n after h => by
      rw [← h]; exact ⟨by simp, Nat.le_refl _, Nat.le_refl _, id⟩
    have tagW8 : ∀ {tagW : Flat.Width}, tagW.bytes = Width.bytes ⟨64, valid⟩ → tagW = .w8 :=
      fun {tagW} h => by cases tagW <;> simp_all [Flat.Width.bytes, Width.bytes]
    cases op
    case add =>
      simp only [M.pure_ok, M.bind_ok, zeroBytes, show 16 ≤ unrollLimit by decide, ↓reduceIte,
        pieces16, copy, List.map] at rest
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, tagW, a₇, tagOk, cp, a₈,
        ⟨k, a₉, kOk, acc, a₁₀, accOk, rfl, rfl⟩, code, after⟩ := rest
      obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
      obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
      obtain rfl := tagW8 tagBytes
      exact finishMem _ acc accBytes code.symm (growsTwo 2 _ after)
        (compute_add computeReady applied)
    case sub =>
      simp only [M.pure_ok, M.bind_ok, zeroBytes, show 16 ≤ unrollLimit by decide, ↓reduceIte,
        pieces16, copy, List.map] at rest
      obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, tagW, a₇, tagOk, cp, a₈,
        ⟨k, a₉, kOk, acc, a₁₀, accOk, rfl, rfl⟩, code, after⟩ := rest
      obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
      obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
      obtain rfl := tagW8 tagBytes
      exact finishMem _ acc accBytes code.symm (growsTwo 2 _ after)
        (compute_sub computeReady applied)
    case mul =>
      simp only [M.pure_ok, M.bind_ok, zeroBytes, show 16 ≤ unrollLimit by decide, ↓reduceIte,
        pieces16, copy, List.map] at rest
      have hc := compute_mul (ctx := run.flat) computeReady applied
      split at rest
      · next whole =>
        simp only [whole, ↓reduceIte] at hc
        simp only [M.pure_ok, M.bind_ok, freshSlot_ok] at rest
        obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, tagW, a₇,
          tagOk, cp, a₈, ⟨k, a₉, kOk, acc, a₁₀, accOk, rfl, rfl⟩, code, after⟩ := rest
        obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
        obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
        obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
        obtain rfl := tagW8 tagBytes
        exact finishMem _ acc accBytes code.symm (growsTwo 4 _ after) hc
      · next small =>
        simp only [small, ↓reduceIte] at hc
        simp only [M.pure_ok, M.bind_ok] at rest
        obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, tagW, a₇, tagOk, cp, a₈,
          ⟨k, a₉, kOk, acc, a₁₀, accOk, rfl, rfl⟩, code, after⟩ := rest
        obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk
        obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
        obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
        obtain rfl := tagW8 tagBytes
        exact finishMem _ acc accBytes code.symm (growsTwo 2 _ after) hc

end Millipede.Lower.Sim
