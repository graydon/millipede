module

public import Millipede.Compile.LowerSimValueProofs

/-!
# The simulation of checked arithmetic

`checked_sim` proves that a checked operation simulates. Its code computes the word and whether
it does not fit, by `compute_add`, `compute_sub` and `compute_mul`, and then writes the
`Result`'s encoding at the destination, by `checked_tail`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {ctx : Flat.Ctx 64} {fst : Flat.State 64} {a b : Flat.Operand}
  {x y r bad : Nat} {ty : Scalar} {res : Val}

/-- A write inside bytes just written replaces part of them. -/
public theorem writeBytes_inside (mem : Memory) (addr k : Nat) (outer inner : List UInt8)
    (inside : k + inner.length ≤ outer.length) :
    (mem.writeBytes addr outer).writeBytes (addr + k) inner =
      mem.writeBytes addr (outer.take k ++ inner ++ outer.drop (k + inner.length)) := by
  simp only [Memory.writeBytes, Memory.mk.injEq, and_true]; funext a
  have hl : (outer.take k).length = k := by
    simp only [List.length_take]; omega
  rw [show (outer.take k ++ inner ++ outer.drop (k + inner.length)).length = outer.length by
      simp [hl]; omega]
  by_cases hi : addr + k ≤ a ∧ a < addr + k + inner.length
  · simp only [hi, show addr ≤ a ∧ a < addr + outer.length by omega, and_self, ↓reduceIte,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left
        (by
          simp [hl]; omega),
      List.getElem?_append_right (by omega), hl, show a - addr - k = a - (addr + k) by omega]
  · simp only [hi, ↓reduceIte]; split
    · simp only [List.getD_eq_getElem?_getD]
      by_cases lt : a - addr < k
      · rw [List.getElem?_append_left
            (by
              simp [hl]; omega),
          List.getElem?_append_left (by omega), List.getElem?_take_of_lt lt]
      · rw [List.getElem?_append_right
            (by
              simp [hl]; omega),
          List.length_append, hl, List.getElem?_drop,
          show k + inner.length + (a - addr - (k + inner.length)) = a - addr by omega]
    · rfl

/-- What a checked operation's computation leaves in `r` and `bad`. Proof-only evidence. -/
private structure Computed (width : Width) (r bad : Nat) (fst fst' : Flat.State 64) (res : Val)
    (ty : Scalar) : Prop where
  /-- the slots below `r` are kept -/
  slots : ∀ j, j < r → fst'.frame.slots j = fst.frame.slots j
  /-- the data block's address is kept -/
  dataAddr : fst'.frame.dataAddr = fst.frame.dataAddr
  /-- memory, events and cost are kept -/
  rest : fst'.mem = fst.mem ∧ fst'.world = fst.world ∧ fst'.cost = fst.cost
  /-- the result and the test -/
  result :
    (∃ n,
        res = .ok (.scalar ty n) ∧
          n < ty.size width ∧ fst'.frame.slots bad = 0 ∧ fst'.frame.slots r = BitVec.ofNat 64 n) ∨
      (res = .err .unit ∧ fst'.frame.slots bad ≠ 0)

/-- An operand whose slot is below `r` keeps its word when a slot from `r` on is set. -/
private theorem Operand.eval_set_above {a : Flat.Operand} {r k : Nat} (below : ∀ j, a = .slot j → j < r)
    (le : r ≤ k) (frame : Flat.Frame 64) (v : Word 64) : a.eval (frame.set k v) = a.eval frame := by
  cases a with
  | imm _ => rfl
  | slot j =>
    have := below j rfl; simp [Flat.Operand.eval, show j ≠ k by omega]

/-- A checked operation on numbers of its type gives `ok` of the exact result, or `err ()`. -/
private theorem checked_apply {op : CheckedOp} {x y : Nat} (h : op.apply width ty x y = some res)
    (hx : x < ty.size width) :
    ∃ exact,
      (exact < ty.size width ∧ res = .ok (.scalar ty exact) ∨
          ty.size width ≤ exact ∧ res = .err .unit) ∧
        (op = .add → exact = x + y) ∧
        (op = .mul → exact = x * y) ∧
        (op = .sub → (y ≤ x ∧ exact = x - y ∨ x < y ∧ res = .err .unit)) := by
  simp only [CheckedOp.apply] at h; split at h; case isFalse => cases h
  cases op <;> simp only [Option.some.injEq] at h <;> subst h
  · exact
      ⟨x + y, by
        split <;>
          first
          | exact .inl ⟨‹_›, rfl⟩
          | exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩,
        fun _ => rfl, nofun, nofun⟩
  · by_cases le : y ≤ x
    · exact ⟨x - y, .inl ⟨by omega, by simp [le]⟩, nofun, nofun, fun _ => .inl ⟨le, rfl⟩⟩
    · exact
        ⟨ty.size width, .inr ⟨Nat.le_refl _, by simp [le]⟩, nofun, nofun, fun _ =>
          .inr ⟨by omega, by simp [le]⟩⟩
  · exact
      ⟨x * y, by
        split <;>
          first
          | exact .inl ⟨‹_›, rfl⟩
          | exact .inr ⟨Nat.le_of_not_lt ‹_›, rfl⟩,
        nofun, fun _ => rfl, nofun⟩

/-- What a checked operation's code needs of its operands and slots. Proof-only evidence. -/
private structure ComputeReady (width : Width) (fst : Flat.State 64) (a b : Flat.Operand) (x y r : Nat)
    (ty : Scalar) : Prop where
  /-- the first operand's word -/
  ha : a.eval fst.frame = BitVec.ofNat 64 x
  /-- the second operand's word -/
  hb : b.eval fst.frame = BitVec.ofNat 64 y
  /-- the first operand's slot is below `r` -/
  aBelow : ∀ j, a = .slot j → j < r
  /-- the second operand's slot is below `r` -/
  bBelow : ∀ j, b = .slot j → j < r
  /-- the first number is of the type -/
  hx : x < ty.size width
  /-- the second number is of the type -/
  hy : y < ty.size width
  /-- the type is a whole word or at most a byte -/
  size : ty.size width = 2 ^ 64 ∨ ty.size width ≤ 256

/-- The code of a checked addition leaves the sum and whether it does not fit. -/
private theorem compute_add (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .add ty x y = some res) :
    ∃ fst',
      Reaches ctx
          (seqs
            [.bin r .add a b,
              if ty.size width - 1 + 1 = 2 ^ 64 then .bin (r + 1) .ult (.slot r) a
              else .bin (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)])
          fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨ha, hb, aBelow, -, hx, hy, size⟩ := ready
  have ⟨hx64, hy64⟩ : x < 2 ^ 64 ∧ y < 2 ^ 64 := by omega
  obtain ⟨exact, cases, sum, -, -⟩ := checked_apply h hx; obtain rfl := sum rfl
  split <;>
    refine
      ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩ <;>
    simp (disch := omega) [Operand.eval_set_above aBelow, ha, hb, Flat.BinOp.eval,
      Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64] <;>
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩ <;>
    first
    | exact .inl ⟨x + y, rfl, lt, by omega, BitVec.ofNat_add_ofNat _ _⟩
    | exact .inr ⟨rfl, by omega⟩

/-- The code of a checked subtraction leaves the difference and whether it does not fit. -/
private theorem compute_sub (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .sub ty x y = some res) :
    ∃ fst',
      Reaches ctx (seqs [.bin r .sub a b, .bin (r + 1) .ult a b]) fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨ha, hb, aBelow, bBelow, hx, hy, size⟩ := ready
  have ⟨hx64, hy64⟩ : x < 2 ^ 64 ∧ y < 2 ^ 64 := by omega
  obtain ⟨exact, cases, -, -, diff⟩ := checked_apply h hx
  refine
    ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
      ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
  simp (disch := omega) [Operand.eval_set_above aBelow, Operand.eval_set_above bBelow, ha, hb,
    Flat.BinOp.eval, Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64, ofNat_sub x y hx64 hy64]
  rcases diff rfl with ⟨le, rfl⟩ | ⟨lt, rfl⟩
  · rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · exact
        .inl
          ⟨x - y, rfl, lt, by omega, by
            apply BitVec.eq_of_toNat_eq; simp; omega⟩
    · omega
  · exact .inr ⟨rfl, lt⟩

/-- The code of a checked multiplication leaves the product and whether it does not fit. -/
private theorem compute_mul (ready : ComputeReady width fst a b x y r ty)
    (h : CheckedOp.apply width .mul ty x y = some res) :
    ∃ fst',
      Reaches ctx
          (if ty.size width - 1 + 1 = 2 ^ 64 then
            seqs
              [.bin r .mul a b, .bin (r + 2) .udiv (.slot r) a, .bin (r + 1) .ne (.slot (r + 2)) b,
                .bin (r + 3) .ne a (.imm 0), .bin (r + 1) .band (.slot (r + 1)) (.slot (r + 3))]
          else seqs [.bin r .mul a b, .bin (r + 1) .ult (.imm (ty.size width - 1)) (.slot r)])
          fst fst' ∧
        Computed width r (r + 1) fst fst' res ty := by
  obtain ⟨ha, hb, aBelow, bBelow, hx, hy, size⟩ := ready
  have ⟨hx64, hy64⟩ : x < 2 ^ 64 ∧ y < 2 ^ 64 := by omega
  obtain ⟨exact, cases, -, prod, -⟩ := checked_apply h hx; obtain rfl := prod rfl
  split
  · refine
      ⟨_,
        Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
          (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
            (Reaches.seqs_cons (Reaches.bin _ _ _ _ _)
              (Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _)))),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [Operand.eval_set_above aBelow, Operand.eval_set_above bBelow, ha, hb,
      Flat.BinOp.eval, BitVec.ofNat_mul_ofNat]
    by_cases zero : x = 0
    · subst zero; simp only [Nat.zero_mul] at *
      rcases cases with ⟨lt, rfl⟩ | ⟨ge, -⟩ <;>
        first
        | exact .inl ⟨0, rfl, lt, by simp, rfl⟩
        | omega
    have small : x * y % 2 ^ 64 / x < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ x) (Nat.mod_lt _ (by decide))
    have q : BitVec.ofNat 64 (x * y) / BitVec.ofNat 64 x = BitVec.ofNat 64 (x * y % 2 ^ 64 / x) :=
      BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt small])
    simp only [mt (ofNat_eq_iff x 0 hx64 (by decide)).1 zero, ↓reduceIte, q,
      ofNat_eq_iff _ _ small hy64]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero zero)];
      exact .inl ⟨x * y, rfl, lt, by simp, rfl⟩
    · have le := Nat.div_mul_le_self (x * y % 2 ^ 64) x
      exact
        .inr
          ⟨rfl, by
            simp [show x * y % 2 ^ 64 / x ≠ y from fun eq => by
                  have := Nat.mod_lt (x * y) (show 0 < 2 ^ 64 by decide);
                  rw [eq, Nat.mul_comm y x] at le; omega]⟩
  · have := Nat.mul_le_mul (show x ≤ 255 by omega) (show y ≤ 255 by omega)
    refine
      ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) (Reaches.bin _ _ _ _ _),
        ⟨fun j lt => by simp (disch := omega) [ite_eq_right], rfl, ⟨rfl, rfl, rfl⟩, ?_⟩⟩
    simp (disch := omega) [ha, hb, Flat.BinOp.eval, BitVec.ofNat_mul_ofNat,
      Nat.mod_eq_of_lt (show x * y < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show ty.size width - 1 < 2 ^ 64 by omega)]
    rcases cases with ⟨lt, rfl⟩ | ⟨ge, rfl⟩ <;>
      first
      | exact .inl ⟨x * y, rfl, lt, by omega, rfl⟩
      | exact .inr ⟨rfl, by omega⟩

/-- A `Result` of a scalar takes sixteen bytes on a 64-bit target. -/
private theorem result_size {valid : 64 = 32 ∨ 64 = 64} (ty : Scalar) :
    Ty.size ⟨64, valid⟩ (.result .unit (.scalar ty)) = 16 := by
  cases ty <;>
    simp [Ty.size, Ty.shape, TyList.shapes, Layout.enumShape, Layout.payloadOffset, Layout.maxAlign,
      Layout.maxSize, Layout.roundUp, Scalar.bytes, Width.bytes]

/-- The payload of a `Result` of a scalar starts at offset 8 on a 64-bit target. -/
private theorem result_payload {valid : 64 = 32 ∨ 64 = 64} (ty : Scalar) :
    Layout.payloadOffset ⟨64, valid⟩
        (TyList.shapes ⟨64, valid⟩ (.cons (.scalar ty) (.cons .unit .nil))) =
      8 := by
  cases ty <;>
    simp [Layout.payloadOffset, TyList.shapes, Ty.shape, Layout.maxAlign, Scalar.bytes, Width.bytes,
      Layout.roundUp]

/-- A conditional whose condition is zero runs its else branch. -/
public theorem Reaches.ite_false {w : Nat} {ctx : Flat.Ctx w} {cond : Flat.Operand} {a b : Flat.Stmt}
    {st st' : Flat.State w} (zero : cond.eval st.frame = 0) (h : Reaches ctx b st st') :
    Reaches ctx (.ite cond a b) st st' :=
  let ⟨fuel, e⟩ := h
  ⟨fuel + 1, by
    simp only [Flat.exec, zero, ↓reduceIte]; exact e⟩

/-- The code after a checked operation's computation writes the `Result`'s encoding. -/
private theorem checked_tail {valid : 64 = 32 ∨ 64 = 64} {homeOf : Path → Option PathHome}
    {r bad addr off : Nat} {acc : Flat.Width} (checked : ty.hasChecked = true)
    (accBytes : acc.bytes = ty.bytes ⟨64, valid⟩)
    (result :
      (∃ n,
          res = .ok (.scalar ty n) ∧
            n < ty.size ⟨64, valid⟩ ∧
            fst.frame.slots bad = 0 ∧ fst.frame.slots r = BitVec.ofNat 64 n) ∨
        (res = .err .unit ∧ fst.frame.slots bad ≠ 0))
    (fits : (fst.frame.slots addr).toNat + off + 16 ≤ 2 ^ 64)
    (writable : fst.mem.writable ((fst.frame.slots addr).toNat + off) 16 = true) :
    ∃ enc,
      Ty.encodeIn ⟨64, valid⟩ homeOf (.result .unit (.scalar ty)) res = some enc ∧
        Reaches ctx
          (seqs
            [seqs
                [.store .w8 (.slot addr) (off + 0) (.imm 0),
                  .store .w8 (.slot addr) (off + 8) (.imm 0)],
              .ite (.slot bad) (.store .w8 (.slot addr) off (.imm 1))
                (seqs
                  [.store .w8 (.slot addr) off (.imm 0),
                    .store acc (.slot addr) (off + 8) (.slot r)])])
          fst { fst with mem := fst.mem.writeBytes ((fst.frame.slots addr).toNat + off) enc } := by
  have word : ty.bytes ⟨64, valid⟩ = 8 ∨ ty.bytes ⟨64, valid⟩ = 1 := by
    cases ty <;> simp only [Scalar.hasChecked, Bool.false_eq_true] at checked <;>
      first
      | exact .inl rfl
      | exact .inr rfl
      | exact .inl (by simp [Scalar.bytes, Width.bytes])
  generalize hbase : (fst.frame.slots addr).toNat = base at fits writable ⊢
  -- every store writes a word's bytes inside the sixteen
  have store :
    ∀ (st : Flat.State 64) (acc : Flat.Width) (k : Nat) (src : Flat.Operand),
      st.frame = fst.frame →
        st.mem.regions = fst.mem.regions →
        k + acc.bytes ≤ 16 →
        Reaches ctx (.store acc (.slot addr) (off + k) src) st
          { st with mem := st.mem.writeNat (base + off + k) acc.bytes (src.eval st.frame).toNat } :=
    fun st acc k src fr rg le => by
    have : 0 < acc.bytes := by cases acc <;> decide
    simpa [Nat.add_assoc] using
      Reaches.store (ctx := ctx) (st := st) (base := .slot addr) (offset := off + k) (src := src)
        (width := acc) (effectiveAddr_ofNat (base := base) (by omega) (by simp [fr, hbase]))
        (by
          simpa [Memory.writable, rg, Nat.add_assoc] using
            writable_within writable (start := k) (len := acc.bytes) le)
  have z :=
    Reaches.seqs_cons (ss := [_]) (store fst .w8 0 (.imm 0) rfl rfl (by decide))
      (store _ .w8 8 (.imm 0) rfl rfl (by decide))
  have app := writeBytes_append fst.mem (base + off) (Memory.natBytes 0 8) (Memory.natBytes 0 8)
  simp only [Memory.natBytes_length] at app
  simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.zero_mod, Flat.Width.bytes, Nat.add_zero,
    Memory.writeNat, app] at z
  have pay := result_payload (valid := valid) ty
  have size :
    (Layout.enumShape ⟨64, valid⟩
          (TyList.shapes ⟨64, valid⟩ (.cons (.scalar ty) (.cons .unit .nil)))).size =
      16 :=
    result_size ty
  have zero8 : Memory.natBytes 0 8 = Layout.zeros 8 := by decide
  rcases result with ⟨n, rfl, nlt, badZ, rW⟩ | ⟨rfl, badNe⟩
  · have nSmall : n < 2 ^ 64 := Nat.lt_of_lt_of_le nlt (Scalar.size_le_64 rfl ty)
    refine
      ⟨Memory.natBytes 0 8 ++ Memory.natBytes n (ty.bytes ⟨64, valid⟩) ++
          Layout.zeros (8 - ty.bytes ⟨64, valid⟩),
        by
        simp [Ty.encodeIn, Ty.encode, nlt, Width.bytes, TyList.encodeAtIn, Layout.enumBytes, pay,
          size, Memory.natBytes_length, Layout.zeros],
        ?_⟩
    have t :=
      Reaches.seqs_cons (ss := [_]) z
        (Reaches.ite_false (cond := .slot bad) (a := .store .w8 (.slot addr) off (.imm 1))
          (by simpa using badZ)
          (Reaches.seqs_cons (ss := [_]) (store _ .w8 0 (.imm 0) rfl rfl (by decide))
            (store _ acc 8 (.slot r) rfl rfl
              (by
                rw [accBytes]; rcases word with h | h <;> omega))))
    rw [accBytes] at t
    simp only [Operand.eval_imm, Operand.eval_slot, rW, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.mod_eq_of_lt nSmall, Flat.Width.bytes, Memory.writeNat] at t
    rw [writeBytes_inside _ _ 0 _ _ (by simp),
      writeBytes_inside _ _ 8 _ _
        (by
          simp; omega)] at t
    rcases word with h | h <;> simp only [h] at t ⊢ <;>
      simpa [zero8, Layout.zeros, List.drop_append] using t
  · refine
      ⟨Memory.natBytes 1 8 ++ Memory.natBytes 0 8, by
        simp [Ty.encodeIn, TyList.encodeAtIn, Layout.enumBytes, pay, size, Width.bytes,
          Memory.natBytes, Layout.zeros, List.map_const'],
        ?_⟩
    have t :=
      Reaches.seqs_cons (ss := [_]) z
        (Reaches.ite_true (cond := .slot bad) (b :=
          seqs [.store .w8 (.slot addr) off (.imm 0), .store acc (.slot addr) (off + 8) (.slot r)])
          (by simpa using badNe) (store _ .w8 0 (.imm 1) rfl rfl (by decide)))
    simp only [Operand.eval_imm, BitVec.toNat_ofNat, Nat.one_mod, Flat.Width.bytes,
      Memory.writeNat] at t
    rw [writeBytes_inside _ _ 0 _ _ (by simp)] at t; simpa using t

/-- A checked operation simulates, by the lemmas about its computation and `checked_tail`. -/
public theorem checked_sim (width : Width) (op : CheckedOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.checked op ty lhs rhs) := by
  obtain ⟨wb, valid⟩ := width
  intro run low chk st fst out before eval
  obtain rfl : wb = 64 := before.inv.runOk.bits
  have lowered := before.lowered
  simp only [lowerExp_checked, lowerChecked, M.bind_ok] at lowered
  obtain ⟨⟨c₁, a⟩, m₁, h₁, ⟨c₂, b⟩, m₂, h₂, rest⟩ := lowered
  have chkTy : chk.ty = some (.result .unit (.scalar ty)) := by
    have h := before.typed; simp only [Check.typeOf, except_bind_ok] at h
    obtain ⟨_, -, _, -, eq⟩ := h
    split at eq <;>
      simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hx, hy, eval⟩ := evalScalar_both eval
  obtain ⟨res, applied, rfl⟩ := Option.map_eq_some_iff.1 eval
  have start := before.start chkTy
  have ltx := start.inv.atom_lt (Atom.evalScalar_eval hx)
  have lty := start.inv.atom_lt (Atom.evalScalar_eval hy)
  obtain ⟨fst₂, reach, reach₂, operands⟩ := operands_reach start.inv h₁ h₂ hx hy
  have hc := CheckedOp.hasChecked_of_apply applied
  have notI32 : ty ≠ .i32 := by
    rintro rfl; simp [Scalar.hasChecked] at hc
  have g₁ := grows_atomOperand _ _ _ _ _ h₁; have g₂ := grows_atomOperand _ _ _ _ _ h₂
  cases hd : low.dest with
  | none =>
    obtain ⟨code, after⟩ := M.pure_ok.1 (hd ▸ rest)
    exact
      code ▸
        hd ▸
        before.stores chkTy operands.fresh ⟨g₁.trans g₂, after ▸ .refl _⟩ (by simp) fun _ =>
          ⟨fst₂, reach₂, hd ▸ OnlyFresh.refl m₂ fst₂⟩
  | slot n
  | pair n => simp [hd, memDest, M.bind_ok] at rest
  | mem addr
    off =>
    obtain ⟨_, _, ⟨rfl, rfl⟩, r, a₃, ⟨rfl, rfl⟩, bad, a₄, ⟨rfl, rfl⟩, rest⟩ := by
      simpa only [hd, memDest, M.pure_ok, M.bind_ok, freshSlot_ok, before.inv.scopeWidth,
        result_size, result_payload] using rest
    have addrBelow : addr < m₂.nextSlot :=
      Nat.lt_of_lt_of_le ((hd ▸ start.dest).reads addr (by simp [destReads])) (g₁.trans g₂).slots
    have computeReady : ComputeReady ⟨64, valid⟩ fst₂ a b x y m₂.nextSlot ty :=
      ⟨by simpa [Scalar.word_of_ne notI32] using operands.first, by
        simpa [Scalar.word_of_ne notI32] using operands.second, fun j h =>
        Nat.lt_of_lt_of_le (atomOperand_below start.inv (h ▸ h₁)) g₂.slots, fun j h =>
        atomOperand_below (start.inv.realloc (start.inv.allocated.grow g₁)) (h ▸ h₂), ltx, lty, by
        cases ty <;> simp_all [Scalar.hasChecked, Scalar.size]⟩
    cases op <;>
      simp only [M.pure_ok, M.bind_ok, zeroBytes, show 16 ≤ unrollLimit by decide, ↓reduceIte,
        show pieces 16 = [(0, .w8), (8, .w8)] by decide, copy, List.map] at rest
    case' mul => split at rest
    all_goals
      obtain ⟨tagW, a₇, tagOk, cp, a₈, ⟨k, a₉, kOk, acc, a₁₀, accOk, rfl, rfl⟩, code, after⟩ := by
        simpa only [M.pure_ok, M.bind_ok, freshSlot_ok, and_assoc, exists_and_left, exists_eq_left,
          exists_eq_left'] using rest
      obtain ⟨tagBytes, rfl⟩ := accessOf_ok tagOk; obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
      obtain ⟨accBytes, rfl⟩ := accessOf_ok accOk
      obtain ⟨fst₃, compReach, computed⟩ :
        ∃ fst₃,
          Reaches run.flat _ fst₂ fst₃ ∧
            Computed ⟨64, valid⟩ m₂.nextSlot (m₂.nextSlot + 1) fst₂ fst₃ res ty :=
        by
        first
        | exact compute_add computeReady applied
        | exact compute_sub computeReady applied
        | (rename_i h64; simpa only [h64, ↓reduceIte] using compute_mul computeReady applied)
      obtain rfl : tagW = .w8 := by
        cases tagW <;> simp only [Flat.Width.bytes, Width.bytes] at tagBytes <;>
          first
          | rfl
          | omega
      refine
        code ▸
          hd ▸
          before.stores chkTy operands.fresh
            ⟨g₁.trans g₂,
              after ▸
                ⟨by
                  simp; omega, Nat.le_refl _, Nat.le_refl _, id, Nat.le_refl _, Nat.le_refl _⟩⟩
            (by simp) fun ready => ?_
      rw [hd] at ready ⊢
      obtain ⟨fits, writable⟩ :=
        DestOk.room ready
          (by
            rw [result_size]; decide);
      rw [result_size] at fits writable
      have addrSame := computed.slots addr addrBelow;
      obtain ⟨memSame, worldSame, costSame⟩ := computed.rest
      obtain ⟨enc, encOk, tail⟩ :=
        checked_tail (homeOf := homeIn run low.scope) (ctx := run.flat) hc accBytes computed.result
          (by
            rw [addrSame]; exact fits)
          (by
            rw [addrSame, memSame]; exact writable)
      have eff : effectiveAddr (fst₂.frame.slots addr) off = (fst₂.frame.slots addr).toNat + off :=
        effectiveAddr_ofNat (by omega) rfl
      exact
        ⟨_, reach _ _ (compReach.seq tail), enc, encOk, computed.slots, computed.dataAddr, by
          simp only [eff, addrSame, memSame], worldSame, costSame⟩

end Millipede.Lower.Sim
