module

public import Millipede.Compile.Hoist
public import Millipede.Extern.CExt

@[expose] public section

/-!
# Byte encodings of programs and C functions

The files that the compiler writes, such as a module's unit and the signature file of its exports,
are built from the encoders of this file, each with a decoder that refuses with a message every
input that is not an encoding. Every field is a sequence of bytes built from five encodings. A
natural number is written in LEB128, seven bits per byte with the high bit set on every byte but
the last. A word is the number it denotes, and the reader refuses one of 2^64 or more. A string is
the length of its UTF-8 encoding followed by those bytes, which must be valid UTF-8. A list is its
length followed by its items. A constructor of an inductive type is a number, its tag, followed by
its arguments.

A lowered program is written in table form, as its functions, each a name, a frame size, a body,
the return operands and the number of argument words, followed by the main statement and the main
frame's size, so a callee's body is written once however many calls name it. A statement is nested
at most as deep as the number written before it, which bounds the reader's recursion.

Each decoder `decX` reads back what its encoder `encX` writes, which the theorem `decX_encX`
states, so a file built from them reads back as the value it was written from.
-/

namespace Millipede.UnitFile

open Flat

/-- A decoder, which reads a value from the front of the input and returns it with the rest. -/
abbrev Dec (α : Type) := List UInt8 → Except String (α × List UInt8)

/-- Runs `d`, then the decoder that `k` makes of its value. -/
def Dec.bind {α β : Type} (d : Dec α) (k : α → Dec β) : Dec β := fun bs =>
  match d bs with
  | .ok (a, r) => k a r
  | .error e => .error e

/-- Returns `a` and reads nothing. -/
def Dec.pure {α : Type} (a : α) : Dec α := fun bs => .ok (a, bs)

/-- Refuses the input with message `m`. -/
def Dec.fail {α : Type} (m : String) : Dec α := fun _ => .error ("unit file: " ++ m)

/-! ## Numbers, strings and lists -/

/-- The LEB128 encoding of `n`, in front of `r`. -/
def encNat (n : Nat) (r : List UInt8) : List UInt8 :=
  if n < 128 then n.toUInt8 :: r else (n % 128 + 128).toUInt8 :: encNat (n / 128) r
termination_by n
decreasing_by omega

/-- Reads a LEB128 number. -/
def decNat : Dec Nat
  | [] => .error "unit file: truncated"
  | b :: bs =>
    if b < 128 then .ok (b.toNat, bs)
    else match decNat bs with
      | .ok (m, r) => .ok (b.toNat - 128 + 128 * m, r)
      | .error e => .error e

theorem decNat_encNat (n : Nat) (r : List UInt8) : decNat (encNat n r) = .ok (n, r) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [encNat]
    split
    · rename_i h
      have : (n.toUInt8).toNat = n := by simp [Nat.toUInt8]; omega
      simp [decNat, UInt8.lt_iff_toNat_lt, this, h]
    · rename_i h
      have hb : ((n % 128 + 128).toUInt8).toNat = n % 128 + 128 := by simp [Nat.toUInt8]; omega
      simp only [decNat, UInt8.lt_iff_toNat_lt, hb, ih (n / 128) (by omega)]
      simp only [UInt8.toNat_ofNat]
      split
      · omega
      · congr 2; omega

/-- A word, as the number it denotes. -/
def encU64 (w : UInt64) (r : List UInt8) : List UInt8 := encNat w.toNat r

/-- Reads a word, refusing a number of 2^64 or more. -/
def decU64 : Dec UInt64 := Dec.bind decNat fun n =>
  if n < UInt64.size then Dec.pure (UInt64.ofNat n) else Dec.fail "word out of range"

theorem decU64_encU64 (w : UInt64) (r : List UInt8) : decU64 (encU64 w r) = .ok (w, r) := by
  simp [decU64, encU64, Dec.bind, decNat_encNat, Dec.pure, UInt64.toNat_lt_size]

/-- A Boolean, as 0 or 1. -/
def encBool (b : Bool) (r : List UInt8) : List UInt8 := encNat (if b then 1 else 0) r

/-- Reads a Boolean. -/
def decBool : Dec Bool := Dec.bind decNat fun
  | 0 => Dec.pure false
  | 1 => Dec.pure true
  | _ => Dec.fail "bad Boolean"

theorem decBool_encBool (b : Bool) (r : List UInt8) : decBool (encBool b r) = .ok (b, r) := by
  cases b <;> simp [decBool, encBool, Dec.bind, decNat_encNat, Dec.pure]

/-- An optional number as one number: `0` for `none` and `n + 1` for `some n`. -/
def natOfOpt : Option Nat → Nat
  | none => 0
  | some n => n + 1

/-- The optional number that `natOfOpt` wrote. -/
def optOfNat : Nat → Option Nat
  | 0 => none
  | n + 1 => some n

@[simp] theorem optOfNat_natOfOpt (c : Option Nat) : optOfNat (natOfOpt c) = c := by
  cases c <;> rfl

/-- A list, as its length and its items. -/
def encList {α : Type} (e : α → List UInt8 → List UInt8) (xs : List α) (r : List UInt8) :
    List UInt8 :=
  encNat xs.length (xs.foldr e r)

/-- Reads `n` items. -/
def decItems {α : Type} (d : Dec α) : Nat → Dec (List α)
  | 0 => Dec.pure []
  | n + 1 => Dec.bind d fun x => Dec.bind (decItems d n) fun xs => Dec.pure (x :: xs)

/-- Reads a list. -/
def decList {α : Type} (d : Dec α) : Dec (List α) := Dec.bind decNat (decItems d)

theorem decList_encList {α : Type} {e : α → List UInt8 → List UInt8} {d : Dec α}
    (xs : List α) (h : ∀ x ∈ xs, ∀ r, d (e x r) = .ok (x, r)) (r : List UInt8) :
    decList d (encList e xs r) = .ok (xs, r) := by
  suffices ∀ xs : List α, (∀ x ∈ xs, ∀ r, d (e x r) = .ok (x, r)) →
      decItems d xs.length (xs.foldr e r) = .ok (xs, r) by
    simp only [decList, encList, Dec.bind, decNat_encNat, this xs h]
  intro xs h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.foldr_cons, decItems, Dec.bind,
      h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Dec.pure]

/-- A byte. -/
def encByte (b : UInt8) (r : List UInt8) : List UInt8 := b :: r

/-- Reads a byte. -/
def decByte : Dec UInt8
  | [] => .error "unit file: truncated"
  | b :: r => .ok (b, r)

/-- A string, as its UTF-8 bytes. -/
def encStr (s : String) (r : List UInt8) : List UInt8 := encList encByte s.toUTF8.data.toList r

/-- Reads a string, refusing bytes that are not UTF-8. -/
def decStr : Dec String := Dec.bind (decList decByte) fun bs =>
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | some s => Dec.pure s
  | none => Dec.fail "a string that is not UTF-8"

theorem decStr_encStr (s : String) (r : List UInt8) : decStr (encStr s r) = .ok (s, r) := by
  have hb : ∀ x ∈ s.toUTF8.data.toList, ∀ r, decByte (encByte x r) = .ok (x, r) :=
    fun _ _ _ => rfl
  have hs : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
    simp only [Array.toArray_toList, String.toUTF8_eq_toByteArray, String.fromUTF8?]
    simp [s.isValidUTF8]; rfl
  simp only [decStr, encStr, Dec.bind, decList_encList _ hb, hs, Dec.pure]

/-! ## Flat programs in table form -/

/-- An operand. -/
def encOperand : Operand → List UInt8 → List UInt8
  | .slot x, r => encNat 0 (encNat x r)
  | .imm w, r => encNat 1 (encU64 w r)

/-- Reads an operand. -/
def decOperand : Dec Operand := Dec.bind decNat fun
  | 0 => Dec.bind decNat fun x => Dec.pure (.slot x)
  | 1 => Dec.bind decU64 fun w => Dec.pure (.imm w)
  | _ => Dec.fail "bad operand"

theorem decOperand_encOperand (a : Operand) (r : List UInt8) :
    decOperand (encOperand a r) = .ok (a, r) := by
  cases a <;> simp [decOperand, encOperand, Dec.bind, decNat_encNat, decU64_encU64, Dec.pure]

/-- The tag of a binary operation. -/
def opTag : Flat.BinOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .udiv => 3 | .umod => 4 | .band => 5 | .bor => 6
  | .bxor => 7 | .shl => 8 | .shr => 9 | .eq => 10 | .ne => 11 | .ult => 12 | .ule => 13

/-- The binary operation with a tag. -/
def opOfTag? : Nat → Option Flat.BinOp
  | 0 => some .add | 1 => some .sub | 2 => some .mul | 3 => some .udiv | 4 => some .umod
  | 5 => some .band | 6 => some .bor | 7 => some .bxor | 8 => some .shl | 9 => some .shr
  | 10 => some .eq | 11 => some .ne | 12 => some .ult | 13 => some .ule | _ => none

/-- Reads a binary operation. -/
def decBinOp : Dec Flat.BinOp := Dec.bind decNat fun n =>
  match opOfTag? n with
  | some op => Dec.pure op
  | none => Dec.fail "bad binary operation"

theorem decBinOp_enc (op : Flat.BinOp) (r : List UInt8) :
    decBinOp (encNat (opTag op) r) = .ok (op, r) := by
  cases op <;> simp [decBinOp, Dec.bind, decNat_encNat, opTag, opOfTag?, Dec.pure]

/-- A tick. -/
def encTick : Tick → List UInt8 → List UInt8
  | .atom w, r => encNat 0 (encNat w r)
  | .let_, r => encNat 1 r
  | .ite, r => encNat 2 r
  | .prim, r => encNat 3 r
  | .div, r => encNat 4 r
  | .loop w, r => encNat 5 (encNat w r)
  | .iter w, r => encNat 6 (encNat w r)
  | .call w, r => encNat 7 (encNat w r)
  | .ctor w, r => encNat 8 (encNat w r)
  | .match_ w, r => encNat 9 (encNat w r)
  | .ext d n, r => encNat 10 (encNat d (encNat n r))
  | .mem d w, r => encNat 11 (encNat d (encNat w r))
  | .ref d, r => encNat 12 (encNat d r)
  | .callR d n w, r => encNat 13 (encNat d (encNat n (encNat w r)))
  | .words w, r => encNat 14 (encNat w r)

/-- Reads a tick. -/
def decTick : Dec Tick := Dec.bind decNat fun
  | 0 => Dec.bind decNat fun w => Dec.pure (.atom w)
  | 1 => Dec.pure .let_
  | 2 => Dec.pure .ite
  | 3 => Dec.pure .prim
  | 4 => Dec.pure .div
  | 5 => Dec.bind decNat fun w => Dec.pure (.loop w)
  | 6 => Dec.bind decNat fun w => Dec.pure (.iter w)
  | 7 => Dec.bind decNat fun w => Dec.pure (.call w)
  | 8 => Dec.bind decNat fun w => Dec.pure (.ctor w)
  | 9 => Dec.bind decNat fun w => Dec.pure (.match_ w)
  | 10 => Dec.bind decNat fun d => Dec.bind decNat fun n => Dec.pure (.ext d n)
  | 11 => Dec.bind decNat fun d => Dec.bind decNat fun w => Dec.pure (.mem d w)
  | 12 => Dec.bind decNat fun d => Dec.pure (.ref d)
  | 13 => Dec.bind decNat fun d => Dec.bind decNat fun n => Dec.bind decNat fun w =>
    Dec.pure (.callR d n w)
  | 14 => Dec.bind decNat fun w => Dec.pure (.words w)
  | _ => Dec.fail "bad tick"

theorem decTick_encTick (t : Tick) (r : List UInt8) : decTick (encTick t r) = .ok (t, r) := by
  cases t <;> simp [decTick, encTick, Dec.bind, decNat_encNat, Dec.pure]

/-- An extern argument. -/
def encExtArg : ExtArg → List UInt8 → List UInt8
  | .word a, r => encNat 0 (encOperand a r)
  | .bytes bs, r => encNat 1 (encList encByte bs r)
  | .mem a n, r => encNat 2 (encOperand a (encOperand n r))
  | .out cap, r => encNat 3 (encNat cap r)
  | .outMem a cap, r => encNat 4 (encOperand a (encOperand cap r))
  | .wordOut a, r => encNat 5 (encOperand a r)

/-- Reads an extern argument. -/
def decExtArg : Dec ExtArg := Dec.bind decNat fun
  | 0 => Dec.bind decOperand fun a => Dec.pure (.word a)
  | 1 => Dec.bind (decList decByte) fun bs => Dec.pure (.bytes bs)
  | 2 => Dec.bind decOperand fun a => Dec.bind decOperand fun n => Dec.pure (.mem a n)
  | 3 => Dec.bind decNat fun cap => Dec.pure (.out cap)
  | 4 => Dec.bind decOperand fun a => Dec.bind decOperand fun cap => Dec.pure (.outMem a cap)
  | 5 => Dec.bind decOperand fun a => Dec.pure (.wordOut a)
  | _ => Dec.fail "bad extern argument"

theorem decExtArg_encExtArg (a : ExtArg) (r : List UInt8) :
    decExtArg (encExtArg a r) = .ok (a, r) := by
  have hb : ∀ bs : List UInt8, ∀ x ∈ bs, ∀ r, decByte (encByte x r) = .ok (x, r) :=
    fun _ _ _ _ => rfl
  cases a <;> simp [decExtArg, encExtArg, Dec.bind, decNat_encNat, decOperand_encOperand,
    decList_encList _ (hb _), Dec.pure]

/-- A memory width, as 0 for `w8` and 1 for `w64`. -/
def encWidth (w : Flat.Width) (r : List UInt8) : List UInt8 :=
  encNat (match w with | .w8 => 0 | .w64 => 1) r

/-- Reads a memory width. -/
def decWidth : Dec Flat.Width := Dec.bind decNat fun
  | 0 => Dec.pure .w8
  | 1 => Dec.pure .w64
  | _ => Dec.fail "bad width"

theorem decWidth_encWidth (w : Flat.Width) (r : List UInt8) : decWidth (encWidth w r) = .ok (w, r) := by
  cases w <;> simp [decWidth, encWidth, Dec.bind, decNat_encNat, Dec.pure]

/-- The nesting depth of a statement, which is 1 for a statement without sub-statements. -/
def depth : Tab.Stmt → Nat
  | .seq a b => max (depth a) (depth b) + 1
  | .ite _ a b => max (depth a) (depth b) + 1
  | .while a _ b => max (depth a) (depth b) + 1
  | _ => 1

/-- A statement. -/
def encStmt : Tab.Stmt → List UInt8 → List UInt8
  | .skip, r => encNat 0 r
  | .seq a b, r => encNat 1 (encStmt a (encStmt b r))
  | .mov x a, r => encNat 2 (encNat x (encOperand a r))
  | .bin op x a b, r => encNat 3 (encNat (opTag op) (encNat x (encOperand a (encOperand b r))))
  | .load w x a off, r => encNat 4 (encWidth w (encNat x (encOperand a (encU64 off r))))
  | .store w a off b, r => encNat 5 (encWidth w (encOperand a (encU64 off (encOperand b r))))
  | .ite c a b, r => encNat 6 (encOperand c (encStmt a (encStmt b r)))
  | .while a c b, r => encNat 7 (encStmt a (encOperand c (encStmt b r)))
  | .call g args dst, r => encNat 8 (encNat g (encList encOperand args (encNat dst r)))
  | .ext sym nr x args c, r =>
    encNat 9 (encStr sym (encBool nr (encNat x (encList encExtArg args (encNat (natOfOpt c) r)))))
  | .tick t, r => encNat 10 (encTick t r)
  | .block x, r => encNat 11 (encNat x r)

/-- Reads a statement nested at most `f` deep. -/
def decStmt : Nat → Dec Tab.Stmt
  | 0 => Dec.fail "a statement nested deeper than its file says"
  | f + 1 => Dec.bind decNat fun
    | 0 => Dec.pure .skip
    | 1 => Dec.bind (decStmt f) fun a => Dec.bind (decStmt f) fun b => Dec.pure (.seq a b)
    | 2 => Dec.bind decNat fun x => Dec.bind decOperand fun a => Dec.pure (.mov x a)
    | 3 => Dec.bind decBinOp fun op => Dec.bind decNat fun x => Dec.bind decOperand fun a =>
      Dec.bind decOperand fun b => Dec.pure (.bin op x a b)
    | 4 => Dec.bind decWidth fun w => Dec.bind decNat fun x => Dec.bind decOperand fun a =>
      Dec.bind decU64 fun off => Dec.pure (.load w x a off)
    | 5 => Dec.bind decWidth fun w => Dec.bind decOperand fun a => Dec.bind decU64 fun off =>
      Dec.bind decOperand fun b => Dec.pure (.store w a off b)
    | 6 => Dec.bind decOperand fun c => Dec.bind (decStmt f) fun a =>
      Dec.bind (decStmt f) fun b => Dec.pure (.ite c a b)
    | 7 => Dec.bind (decStmt f) fun a => Dec.bind decOperand fun c =>
      Dec.bind (decStmt f) fun b => Dec.pure (.while a c b)
    | 8 => Dec.bind decNat fun g => Dec.bind (decList decOperand) fun args =>
      Dec.bind decNat fun dst => Dec.pure (.call g args dst)
    | 9 => Dec.bind decStr fun sym => Dec.bind decBool fun nr => Dec.bind decNat fun x =>
      Dec.bind (decList decExtArg) fun args => Dec.bind decNat fun c =>
        Dec.pure (.ext sym nr x args (optOfNat c))
    | 10 => Dec.bind decTick fun t => Dec.pure (.tick t)
    | 11 => Dec.bind decNat fun x => Dec.pure (.block x)
    | _ => Dec.fail "bad statement"

theorem decStmt_encStmt (s : Tab.Stmt) :
    ∀ (f : Nat) (r : List UInt8), depth s ≤ f → decStmt f (encStmt s r) = .ok (s, r) := by
  have ho : ∀ xs : List Operand, ∀ x ∈ xs, ∀ r, decOperand (encOperand x r) = .ok (x, r) :=
    fun _ x _ r => decOperand_encOperand x r
  have he : ∀ xs : List ExtArg, ∀ x ∈ xs, ∀ r, decExtArg (encExtArg x r) = .ok (x, r) :=
    fun _ x _ r => decExtArg_encExtArg x r
  induction s with
  | seq a b iha ihb =>
    intro f r h; cases f with
    | zero => simp [depth] at h
    | succ f =>
      simp only [depth, Nat.add_le_add_iff_right, Nat.max_le] at h
      simp [decStmt, encStmt, Dec.bind, decNat_encNat, iha f _ h.1, ihb f _ h.2, Dec.pure]
  | ite c a b iha ihb =>
    intro f r h; cases f with
    | zero => simp [depth] at h
    | succ f =>
      simp only [depth, Nat.add_le_add_iff_right, Nat.max_le] at h
      simp [decStmt, encStmt, Dec.bind, decNat_encNat, decOperand_encOperand, iha f _ h.1,
        ihb f _ h.2, Dec.pure]
  | «while» a c b iha ihb =>
    intro f r h; cases f with
    | zero => simp [depth] at h
    | succ f =>
      simp only [depth, Nat.add_le_add_iff_right, Nat.max_le] at h
      simp [decStmt, encStmt, Dec.bind, decNat_encNat, decOperand_encOperand, iha f _ h.1,
        ihb f _ h.2, Dec.pure]
  | call g args dst =>
    intro f r h; cases f with
    | zero => simp [depth] at h
    | succ f =>
      simp [decStmt, encStmt, Dec.bind, decNat_encNat, decList_encList _ (ho _), Dec.pure]
  | ext sym nr x args c =>
    intro f r h; cases f with
    | zero => simp [depth] at h
    | succ f =>
      simp [decStmt, encStmt, Dec.bind, decNat_encNat, decStr_encStr, decBool_encBool,
        decList_encList _ (he _), Dec.pure]
  | _ =>
    intro f r h; cases f with
    | zero => simp [depth] at h
    | succ f =>
      simp [decStmt, encStmt, Dec.bind, decNat_encNat, decOperand_encOperand, decU64_encU64,
        decWidth_encWidth, decBinOp_enc, decTick_encTick, Dec.pure]

/-- A statement, after the depth that bounds the reader's recursion. -/
def encTop (s : Tab.Stmt) (r : List UInt8) : List UInt8 := encNat (depth s) (encStmt s r)

/-- Reads a statement with the depth before it. -/
def decTop : Dec Tab.Stmt := Dec.bind decNat decStmt

theorem decTop_encTop (s : Tab.Stmt) (r : List UInt8) : decTop (encTop s r) = .ok (s, r) := by
  simp [decTop, encTop, Dec.bind, decNat_encNat, decStmt_encStmt s _ r (Nat.le_refl _)]

/-- A function of the table: its name, frame, body, return operands, argument words
and block size. -/
def encFn (fn : Tab.Fn) (r : List UInt8) : List UInt8 :=
  encStr fn.name (encNat fn.frame (encTop fn.body (encList encOperand fn.ret
    (encNat fn.words (encNat fn.data r)))))

/-- Reads a function of the table. -/
def decFn : Dec Tab.Fn :=
  Dec.bind decStr fun name => Dec.bind decNat fun frame =>
  Dec.bind decTop fun body =>
  Dec.bind (decList decOperand) fun ret => Dec.bind decNat fun words =>
  Dec.bind decNat fun data => Dec.pure { name, frame, body, ret, words, data }

theorem decFn_encFn (fn : Tab.Fn) (r : List UInt8) : decFn (encFn fn r) = .ok (fn, r) := by
  simp [decFn, encFn, Dec.bind, decStr_encStr, decNat_encNat, decTop_encTop,
    decList_encList _ (fun x _ r => decOperand_encOperand x r), Dec.pure]

/-- A program in table form: its functions, its main statement and its main frame's size. -/
def encTab (tp : Tab.Prog) (r : List UInt8) : List UInt8 :=
  encList encFn tp.funs (encTop tp.main (encNat tp.frame r))

/-- Reads a program in table form. -/
def decTab : Dec Tab.Prog :=
  Dec.bind (decList decFn) fun funs => Dec.bind decTop fun main => Dec.bind decNat fun frame =>
  Dec.pure { funs, main, frame }

theorem decTab_encTab (tp : Tab.Prog) (r : List UInt8) : decTab (encTab tp r) = .ok (tp, r) := by
  simp [decTab, encTab, Dec.bind, decList_encList _ (fun x _ r => decFn_encFn x r), decTop_encTop,
    decNat_encNat, Dec.pure]

/-! ## C functions

A unit records the C functions its program calls with the cost and stack each declares, which the
ledger prints. A declared cost is written as a tag and its arguments, nested at most as deep as
the number written before it. -/

/-- The nesting depth of a cost expression, which is 1 for one without sub-expressions. -/
def costDepth : CostExp → Nat
  | .add a b => max (costDepth a) (costDepth b) + 1
  | .mul a b => max (costDepth a) (costDepth b) + 1
  | _ => 1

/-- A cost expression. -/
def encCost : CostExp → List UInt8 → List UInt8
  | .const n, r => encNat 0 (encNat n r)
  | .word i x, r => encNat 1 (encNat i (encStr x r))
  | .len j x, r => encNat 2 (encNat j (encStr x r))
  | .add a b, r => encNat 3 (encCost a (encCost b r))
  | .mul a b, r => encNat 4 (encCost a (encCost b r))

/-- Reads a cost expression nested at most `f` deep. -/
def decCost : Nat → Dec CostExp
  | 0 => Dec.fail "a cost nested deeper than its file says"
  | f + 1 => Dec.bind decNat fun
    | 0 => Dec.bind decNat fun n => Dec.pure (.const n)
    | 1 => Dec.bind decNat fun i => Dec.bind decStr fun x => Dec.pure (.word i x)
    | 2 => Dec.bind decNat fun j => Dec.bind decStr fun x => Dec.pure (.len j x)
    | 3 => Dec.bind (decCost f) fun a => Dec.bind (decCost f) fun b => Dec.pure (.add a b)
    | 4 => Dec.bind (decCost f) fun a => Dec.bind (decCost f) fun b => Dec.pure (.mul a b)
    | _ => Dec.fail "bad cost"

theorem decCost_encCost (e : CostExp) :
    ∀ (f : Nat) (r : List UInt8), costDepth e ≤ f → decCost f (encCost e r) = .ok (e, r) := by
  induction e with
  | add a b iha ihb | mul a b iha ihb =>
    intro f r h; cases f with
    | zero => simp [costDepth] at h
    | succ f =>
      simp only [costDepth, Nat.add_le_add_iff_right, Nat.max_le] at h
      simp [decCost, encCost, Dec.bind, decNat_encNat, iha f _ h.1, ihb f _ h.2, Dec.pure]
  | _ =>
    intro f r h; cases f with
    | zero => simp [costDepth] at h
    | succ f => simp [decCost, encCost, Dec.bind, decNat_encNat, decStr_encStr, Dec.pure]

/-- A declared cost or its absence, with the depth before a cost. -/
def encOptCost : Option CostExp → List UInt8 → List UInt8
  | none, r => encNat 0 r
  | some e, r => encNat 1 (encNat (costDepth e) (encCost e r))

/-- Reads a declared cost or its absence. -/
def decOptCost : Dec (Option CostExp) := Dec.bind decNat fun
  | 0 => Dec.pure none
  | 1 => Dec.bind decNat fun f => Dec.bind (decCost f) fun e => Dec.pure (some e)
  | _ => Dec.fail "bad declared cost"

theorem decOptCost_encOptCost (c : Option CostExp) (r : List UInt8) :
    decOptCost (encOptCost c r) = .ok (c, r) := by
  cases c <;> simp [decOptCost, encOptCost, Dec.bind, decNat_encNat,
    decCost_encCost _ _ _ (Nat.le_refl _), Dec.pure]

/-- A C function: its symbol, declared cost and declared stack. -/
def encCExt (x : String × CExt) (r : List UInt8) : List UInt8 :=
  encStr x.1 (encOptCost x.2.cost (encNat (natOfOpt x.2.stack) r))

/-- Reads a C function. -/
def decCExt : Dec (String × CExt) :=
  Dec.bind decStr fun sym => Dec.bind decOptCost fun cost => Dec.bind decNat fun stack =>
  Dec.pure (sym, { cost, stack := optOfNat stack })

theorem decCExt_encCExt (x : String × CExt) (r : List UInt8) :
    decCExt (encCExt x r) = .ok (x, r) := by
  simp [decCExt, encCExt, Dec.bind, decStr_encStr, decOptCost_encOptCost, decNat_encNat, Dec.pure]

end Millipede.UnitFile
