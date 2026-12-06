module

public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimChecked
public import Millipede.Compile.LowerSimLet
public import Millipede.Compile.LowerSimReturn
public import Millipede.Compile.LowerSimSwitch

/-!
# lower's correctness from its parts

`statement_of_parts` proves `Lower.Statement` from the simulation statements of the Core
constructs, of a whole function and of the borrow checker's soundness, which `Parts` collects.
Every term simulates, `expSim`, by structural induction on the term, each case being the
statement of its construct, or a proved theorem such as `atom_sim`, `seq_sim`, `ret_sim`,
`loop_sim` or `letIn_sim`, applied to the simulation of its parts. `Fn.Statement` turns the
simulation of a function's body into the function's realising its Core meaning. The constructs
still open are stated here: the places, read, borrowed, sliced or measured at the location
`resolvePlace` finds; assignments, which lower the right side into the place's home; calls, whose
callees realise their meanings by `Callees`; and a whole function, whose `Run` is built at entry.

`ret_sim` proves that `return` simulates: `atomSrc_found` finds the returned atom, and
`emitReturn` turns its value into the words `Lower.resultRepresents` asks for. A scalar is its own
word, a value of at most two words in the data block is read into words by `bytesToWord`, which
leaves the little-endian number of its bytes, and a wider value is copied into the hidden result
buffer, which lies apart from every cell and inside the spans the caller passed.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## `return` -/

/-- What `emitReturn` needs: the states are related before the code that found the returned
atom, which left it where `AtomFound` says, the scope's result class is its result type's, and
`emitReturn` is lowered after the term began. This is proof-only evidence. -/
structure ReturnReady {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (code : Flat.Stmt) (st : Core.State) (fst₀ fst : Flat.State width.bits) (src : Src) (v : Val) :
    Prop where
  /-- the states are related before the atom's code -/
  inv : Inv run scope alloc st fst₀
  /-- the atom's code left the value where the source says -/
  found : AtomFound run scope alloc mid code fst₀ fst scope.resultTy v src
  /-- the scope's result class is its result type's -/
  cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result
  /-- `emitReturn` is lowered after the term began -/
  below : alloc.nextSlot ≤ mid.nextSlot

/-- `emitReturn` returns words that represent the value, and keeps `Inv`. A value of no bytes
returns no word; a scalar in an operand is its own word; the bytes of a value of one or two words
are read into words by `bytesToWord`; and a wider value is copied into the hidden buffer, whose
address is returned. -/
theorem emitReturn_ends {width : Width} {run : Run width} {scope : Scope} {alloc mid after : Alloc}
    {st : Core.State} {fst₀ fst : Flat.State width.bits} {src : Src} {v : Val}
    {found code : Flat.Stmt} (ready : ReturnReady run scope alloc mid found st fst₀ fst src v)
    (lowered : emitReturn scope src mid = .ok (code, after)) :
    ∃ vals fst', Ends run.flat code fst (.ret vals fst') ∧ Returns run scope v vals fst'.mem ∧
      Inv run scope alloc st fst' := by
  obtain ⟨inv₀, ⟨-, onlyFresh, holds, srcBelow, -, memCell⟩, cls, below⟩ := ready
  have inv := onlyFresh.inv inv₀
  have bits := inv.runOk.bits
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  rw [inv.scopeWidth] at cls
  obtain ⟨noRef, shape⟩ := ofTy_ok cls
  rw [bytes8] at shape
  cases src with
  | pair n =>
    -- the source is never a pair, since the result type holds no slice
    simp only [SrcAt, Holds] at holds
    split at holds
    · simp_all [Ty.holdsRef]
    · exact holds.elim
  | none =>
    obtain ⟨unitTy, rfl⟩ := holds
    have : scope.result = .none := by
      rcases shape with ⟨h, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos⟩
      · exact h
      all_goals (rw [unitTy] at pos; simp [Ty.size, Ty.shape] at pos)
    simp only [emitReturn, this, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨[], fst, Ends.ret fst [], by simp [Returns, resultRepresents, this, unitTy, Ty.encode],
      inv⟩
  | word op =>
    obtain ⟨admits, n, hw, opWord⟩ := holds
    obtain ⟨s, sTy, rfl, fits⟩ : ∃ s, scope.resultTy = .scalar s ∧ v = .scalar s n ∧
        n < s.size width := by
      generalize scope.resultTy = ty at noRef admits hw
      cases ty <;> cases v <;> simp_all [wordOf, Ty.holdsRef, Ty.admits]
    have small := Layout.scalar_size_le width s
    have sBytes : s.bytes width ≤ 8 := by cases s <;> simp [Scalar.bytes, bytes8]
    have sPos : 0 < s.bytes width := by cases s <;> simp [Scalar.bytes, bytes8]
    have size : scope.resultTy.size width = s.bytes width := by rw [sTy]; rfl
    have one : scope.result = .words 1 (s.bytes width) := by
      rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [size] at * <;> first
        | exact h | omega
    simp only [emitReturn, one, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    refine ⟨_, fst, Ends.ret fst [op], ?_, inv⟩
    have nLt : n < 2 ^ width.bits := by
      rw [bits]; have : 256 ^ s.bytes width ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) sBytes
      simp at this; omega
    simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
      List.map_cons, List.map_nil, opWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nLt,
      resultWords_scalar (width := width) sBytes fits, beq_self_eq_true]
  | mem t o =>
    obtain ⟨bytes, enc, fitsAddr, readable, read⟩ := holds
    have len := Ty.encodeIn_length width _ _ v bytes enc
    rw [Ty.encodeIn_eq width _ _ noRef, ← read, len] at enc
    rw [len, show 2 ^ width.bits = 2 ^ 64 by rw [bits]] at fitsAddr
    rw [len] at readable
    have tBelow : t < mid.nextSlot := srcBelow t (by simp [srcSlots])
    rcases shape with ⟨none, zero⟩ | ⟨one, pos, le⟩ | ⟨two, gt, le⟩ | ⟨hidden, gt⟩
    · -- a value of no bytes returns no word
      simp only [emitReturn, none, M.pure_ok] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      refine ⟨[], fst, Ends.ret fst [], ?_, inv⟩
      simp [Returns, resultRepresents, none, enc, zero, Memory.readBytes]
    · -- a value of one word is read into one slot
      simp only [emitReturn, one, M.bind_ok, freshSlot_ok, ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, rfl, rfl⟩ := lowered
      obtain ⟨fst₂, reach, fresh⟩ := bytesToWord_reaches (ctx := run.flat) (st := fst) firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.min_le_right _ _, fits := by have := fitsAddr pos; omega,
          readable := by
            simpa using readable_within readable (start := 0)
              (len := min (scope.resultTy.size width) 8) (by omega) }
      have r1Word := fresh.slots mid.nextSlot (by simp)
      simp only [Frame.set_slots, ↓reduceIte] at r1Word
      refine ⟨_, fst₂, Ends.seq_normal reach (Ends.ret fst₂ _), ?_,
        ((OnlyFresh.set (alloc := alloc) (by omega) _).trans (fresh.mono (by simp; omega))).inv inv⟩
      simp only [Returns, resultRepresents, one, enc, (resultWords_read _ _ _).1,
        List.map_cons, List.map_nil, Flat.Operand.eval, r1Word, BitVec.toNat_ofNat, bits,
        Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (Nat.min_le_right _ _)), beq_self_eq_true]
    · -- a value of two words is read into two slots
      simp only [emitReturn, two, M.bind_ok, freshSlot_ok, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, r2, a₃, ⟨rfl, rfl⟩, second, a₄, secondOk,
        rfl, rfl⟩ := lowered
      have a₂Slot := bytesToWord_after firstOk
      dsimp only at a₂Slot
      have pos : 0 < scope.resultTy.size width := by omega
      have fits := fitsAddr pos
      have minFirst : min (scope.resultTy.size width) 8 = 8 := by omega
      rw [minFirst] at firstOk
      obtain ⟨fst₂, reach₁, fresh₁⟩ := bytesToWord_reaches (ctx := run.flat) (st := fst) firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.le_refl _, fits := by omega,
          readable := by simpa using readable_within readable (start := 0) (len := 8) (by omega) }
      have tSame : fst₂.frame.slots t = fst.frame.slots t := by
        simpa [show t ≠ mid.nextSlot by omega] using fresh₁.slots t (by simp; omega)
      obtain ⟨fst₃, reach₂, fresh₂⟩ := bytesToWord_reaches (ctx := run.flat) (st := fst₂)
        secondOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := by omega, fits := by rw [tSame]; omega,
          readable := by
            rw [tSame, fresh₁.mem, ← Nat.add_assoc]
            exact readable_within readable (by omega) }
      have r1Word := fresh₁.slots mid.nextSlot (by simp)
      simp only [Frame.set_slots, ↓reduceIte] at r1Word
      have r1Kept := fresh₂.slots mid.nextSlot (by simp; omega)
      simp only [Frame.set_slots, show mid.nextSlot ≠ a₂.nextSlot by omega, ite_false] at r1Kept
      have r2Word := fresh₂.slots a₂.nextSlot (by simp)
      simp only [Frame.set_slots, ↓reduceIte] at r2Word
      refine ⟨_, fst₃, Ends.seqs_cons reach₁ (Ends.seqs_cons reach₂ (Ends.ret fst₃ _)), ?_,
        ((OnlyFresh.set (alloc := alloc) (by omega) _).trans
          ((fresh₁.mono (by simp; omega)).trans
            ((OnlyFresh.set (alloc := alloc) (by omega) _).trans
              (fresh₂.mono (by simp; omega))))).inv inv⟩
      have minSecond : min (scope.resultTy.size width - 8) 8 = scope.resultTy.size width - 8 := by
        omega
      simp only [Returns, resultRepresents, two, enc, fresh₁.mem,
        (resultWords_read _ _ _).2, minFirst, minSecond, List.map_cons, List.map_nil,
        Flat.Operand.eval, r1Kept, r1Word, r2Word, tSame, Nat.add_assoc,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (bytesToNat_readBytes_lt _ _ (Nat.le_refl 8)),
        Nat.mod_eq_of_lt
          (bytesToNat_readBytes_lt _ _ (by omega : scope.resultTy.size width - 8 ≤ 8)),
        beq_self_eq_true]
    · -- a wider value is copied into the hidden buffer, whose address is returned
      simp only [emitReturn, hidden, M.bind_ok, M.pure_ok, copy] at lowered
      obtain ⟨c, a₁, copied, rfl, rfl⟩ := lowered
      rw [inv.scopeWidth] at copied
      have pos : 0 < scope.resultTy.size width := by omega
      obtain ⟨hiddenFits, hiddenWritable, inside, apart⟩ := inv.hiddenBuf _ hidden
      rw [bits] at hiddenFits
      have hiddenSlot : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hidden]
      have hiddenWord := inv.hidden _ hiddenSlot
      have hiddenAt : (fst.frame.slots scope.hiddenSlot).toNat = run.hidden := by
        rw [hiddenWord, BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega)]
      -- the value's bytes are a cell's, which shares none with the hidden buffer
      obtain ⟨j, cell, base, cellAt, cellTy, cellPlace, atBase⟩ := memCell t o rfl
      have disjoint := apart cell (List.mem_of_getElem? cellAt)
        ⟨base, scope.resultTy.size width, cell.writable⟩ (by simp [Cell.span, cellPlace, cellTy])
      rw [← atBase pos] at disjoint
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at disjoint
      obtain ⟨fst₂, reach, fresh⟩ := copyBytes_reaches (ctx := run.flat)
        (slots := ⟨t, o, scope.hiddenSlot, 0⟩)
        (copy := ⟨(fst.frame.slots t).toNat + o, run.hidden, scope.resultTy.size width, fst.mem⟩)
        copied
        { bits, srcBelow := tBelow
          dstBelow := Nat.lt_of_lt_of_le (inv.allocated.hidden _ hiddenSlot) below
          ok := ⟨fitsAddr pos, hiddenFits, readable, hiddenWritable, by dsimp only; omega⟩
          mem := rfl, srcAt := rfl, dstAt := by simp [hiddenAt] }
      have hiddenKept := fresh.slots scope.hiddenSlot
        (Nat.lt_of_lt_of_le (inv.allocated.hidden _ hiddenSlot) below)
      refine ⟨_, fst₂, Ends.seq_normal reach (Ends.ret fst₂ _), ?_,
        (fresh.mono below).inv (inv.writeApart (by simpa [readBytes_length] using apart)
          fun a lo hi => .inr (inside a lo (by simpa [readBytes_length] using hi)).2)⟩
      have written := readBytes_writeBytes_self fst.mem run.hidden
        (fst.mem.readBytes ((fst.frame.slots t).toNat + o) (scope.resultTy.size width))
      rw [readBytes_length] at written
      simp only [Returns, resultRepresents, hidden, enc, fresh.mem, ByteCopy.after,
        List.map_cons, List.map_nil, Flat.Operand.eval, hiddenKept, hiddenWord,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega : run.hidden < 2 ^ 64),
        readBytes_length, written, beq_self_eq_true, Bool.and_self]

/-- How `lower` lowers `return`: the code that finds the atom, then `emitReturn`. -/
theorem lowered_ret {a : Atom} {low : Lowered}
    (h : lowerExp low.scope (.ret a) low.dest low.before = .ok (low.code, low.after)) :
    ∃ code src ty mid ret, atomSrc low.scope a low.before = .ok ((code, src, ty), mid) ∧
      emitReturn low.scope src mid = .ok (ret, low.after) ∧
      low.code = .seq (.tick 1) (.seq code ret) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, ret, after, retOk, eq, rfl⟩ := h
  exact ⟨code, src, ty, mid, ret, srcOk, retOk, eq.symm⟩

/-- `return` simulates: its code finds the atom and returns words that represent its value, with
`Inv` kept, so it finishes as Core's `return` does. -/
theorem ret_sim (width : Width) (a : Atom) : ExpSim width (.ret a) := by
  intro run low chk target st fst out before eval
  obtain ⟨code, src, ty, mid, ret, srcOk, retOk, lowCode⟩ := lowered_ret before.lowered
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have inv := before.inv.tick 1
  -- the atom's code, then `emitReturn`
  obtain ⟨fst₁, found⟩ := atomSrc_found inv srcOk value
  have tyEq := atomSrc_typed (t := low.scope.resultTy) before.agrees
    (by rw [← before.agrees.result]; exact typed_ret before.typed) srcOk
  subst tyEq
  obtain ⟨vals, fst₂, ends, returns, inv₂⟩ := emitReturn_ends
    ⟨inv, found, before.agrees.resultClass, (grows_atomSrc _ _ _ _ _ srcOk).slots⟩ retOk
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal found.reach ends)
  exact ⟨fuel, by rw [lowCode, ran]; exact ⟨v, rfl, returns, inv₂⟩⟩

/-! ## The open constructs and the composition -/

/-- Reading a place copies the value at its path to the destination. -/
def Read.Statement : Prop := ∀ width p, ExpSim width (.read p)

/-- A borrow of a place puts the address of its path in the destination. -/
def Borrow.Statement : Prop := ∀ width exclusive p, ExpSim width (.borrow exclusive p)

/-- A double borrow puts the addresses of both paths in the destination. -/
def Borrow2.Statement : Prop := ∀ width p q, ExpSim width (.borrow2 p q)

/-- A slice puts the address of its first element and its length in the destination. -/
def Slice.Statement : Prop := ∀ width exclusive p lo hi, ExpSim width (.slice exclusive p lo hi)

/-- The length of an array or slice place is put in the destination. -/
def Len.Statement : Prop := ∀ width p, ExpSim width (.len p)

/-- A structure or array built from atoms is encoded at the destination. -/
def Mk.Statement : Prop := ∀ width ty args, ExpSim width (.mk ty args)

/-- An enum value built from a constructor and a payload atom is encoded at the destination. -/
def Ctor.Statement : Prop := ∀ width ty tag payload, ExpSim width (.ctor ty tag payload)

/-- A `match` on an enum simulates when its arms do. -/
def MatchEnum.Statement : Prop :=
  ∀ width scrut arms, ArmsSim width arms → ExpSim width (.matchEnum scrut arms)

/-- An assignment simulates when its right side does. -/
def Assign.Statement : Prop :=
  ∀ width p rhs, ExpSim width rhs → ExpSim width (.assign p rhs)

/-- A call leaves the Core call's result at the destination and its final values in the
arguments' places. -/
def Call.Statement : Prop := ∀ width callee sig args, ExpSim width (.call callee sig args)

/-- A lowered function realises its Core function when its body simulates and the borrow checker
is sound, under the premises of `Lower.Statement`. -/
def Fn.Statement : Prop :=
  Borrow.NoAlias.Statement → ∀ (width : Width) (core : Core.Ctx) (flat : Flat.Ctx width.bits) (f : Core.Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool),
    ExpSim width f.body →
    lowerFn width f = .ok flatFn →
    Premises width core flat f flatFn dataAddr free →
    Realises width free f.sig (f.meaning core) (Runs width flat flatFn dataAddr)

/-- The simulation statements `Lower.Statement` is proved from, one for each Core construct and
one for a whole function. This is proof-only evidence. -/
structure Parts : Prop where
  /-- reading a place -/
  read : Read.Statement
  /-- borrows -/
  borrow : Borrow.Statement
  /-- double borrows -/
  borrow2 : Borrow2.Statement
  /-- slices -/
  slice : Slice.Statement
  /-- lengths -/
  len : Len.Statement
  /-- structures and arrays -/
  build : Mk.Statement
  /-- enum constructors -/
  ctor : Ctor.Statement
  /-- calls -/
  call : Call.Statement
  /-- a `let`'s value holds no reference to its variable -/
  letEscape : LetEscape.Statement
  /-- assignments -/
  assign : Assign.Statement
  /-- `match` on an enum -/
  matchEnum : MatchEnum.Statement
  /-- a whole function -/
  fn : Fn.Statement
  /-- the borrow checker is sound -/
  noAlias : Borrow.NoAlias.Statement

mutual
/-- Every term simulates, given the statements of the constructs. The proof is by structural
induction on the term, applying the statement of each construct to its parts. -/
theorem expSim (parts : Parts) (width : Width) : (e : Exp) → ExpSim width e
  | .atom a => atom_sim width a
  | .bin op ty lhs rhs => bin_sim width op ty lhs rhs
  | .checked op ty lhs rhs => checked_sim width op ty lhs rhs
  | .un op ty arg => un_sim width op ty arg
  | .read p => parts.read width p
  | .borrow exclusive p => parts.borrow width exclusive p
  | .borrow2 p q => parts.borrow2 width p q
  | .slice exclusive p lo hi => parts.slice width exclusive p lo hi
  | .len p => parts.len width p
  | .mk ty args => parts.build width ty args
  | .ctor ty tag payload => parts.ctor width ty tag payload
  | .call callee sig args => parts.call width callee sig args
  | .letIn _ bound body =>
    letIn_sim width parts.letEscape (expSim parts width bound) (expSim parts width body)
  | .assign p rhs => parts.assign width p rhs (expSim parts width rhs)
  | .seq first second =>
    seq_sim width (expSim parts width first) (expSim parts width second)
  | .ite _ thenBranch elseBranch =>
    ite_sim width (expSim parts width thenBranch) (expSim parts width elseBranch)
  | .matchEnum scrut arms => parts.matchEnum width scrut arms (armsSim parts width arms)
  | .switch scrut cases arms dflt =>
    switch_sim width (armsSim parts width arms) (expSim parts width dflt)
  | .loop _ _ _ _ body => loop_sim width (expSim parts width body)
  | .brk => brk_sim width
  | .cont => cont_sim width
  | .ret a => ret_sim width a
/-- Every arm of a list simulates, given the statements of the constructs. -/
theorem armsSim (parts : Parts) (width : Width) : (arms : ExpList) → ArmsSim width arms
  | .nil => trivial
  | .cons arm rest => ⟨expSim parts width arm, armsSim parts width rest⟩
end

/-- `Lower.Statement` follows from the simulation statements of the constructs and of a whole
function: the body of every function simulates by `expSim`, and `Fn.Statement` makes the
function realise its Core meaning. -/
theorem statement_of_parts (parts : Parts) : Lower.Statement :=
  fun width core flat f flatFn dataAddr free lowered premises =>
    parts.fn parts.noAlias width core flat f flatFn dataAddr free (expSim parts width f.body)
      lowered premises

end Millipede.Lower.Sim
