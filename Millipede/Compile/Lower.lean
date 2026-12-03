module

public import Millipede.Core.Program
public import Millipede.Top.Statement
public import Millipede.Compile.Flat

@[expose] public section

/-!
# Lowering Core to Flat

`lower` translates a Core program to Flat. Each Core value lives in byte-addressed memory, laid
out by its `Shape` and related to the Core value by `Data.repr`, except a small value that is
never addressed, which lives in frame slots instead.


Each activation, which is the program's main code or one call, owns a block of memory, which the
semantics places on each call and whose address the activation's first statement `block BP` writes
to frame slot `BP`. Every variable of the activation has a static location `Loc`: its value at an
offset from the base pointer, or the 8-byte address of its value stored at such an offset when the
variable is a reference. A block is allocated statically by a watermark. A call's argument copies
and result buffer sit in the caller's block at its watermark, and the callee's block holds its
saved parameter words, its result and its body's own data.

The root of a program is at offset `0` of the main activation's block. `init` builds it in
place. A step that hands back its parameter runs on the root in place, and any other step writes
its result to a temporary above the root, which is then copied over it.

The first `FR` frame slots of an activation are the base pointer and scratch slots for addresses,
operands and extern arguments. The slots of the slot-resident variables follow them.


A variable whose value is never addressed, and whose type is a flat shape of one byte or of one to
`SLOT_CAP` whole words, is kept in consecutive frame slots as its bytes chunked into 64-bit
words. Its uses become slot reads and writes, so no address is formed. This applies to the binders
of `let`, of `match` and `case` arms, of `take` and of an extern's result word, to loop counters,
accumulators and loop-carried variables, and to a callee's one-word parameters. Anything else
stays in memory, which is always correct.

Values of slot-resident type are computed straight into their slots when every tail of the term
allows it, and through memory and loads otherwise. A `match` or `case` on a slot-resident value
tests the low byte of its first word and takes the payload from the words after it. A whole-word
field of a slot-resident structure is read and written as its slots. A call returns a result of
slot-resident type as words and passes one-word parameters in its argument list.


`lowerM e tm pos` with `pos = ⟨ρ, n, d⟩` writes the value of `e` at offset `d`, which its caller
allocated below the watermark `n`, in a frame whose variables lie as `ρ` says. Both branches of a
conditional write the same destination, so a join needs no copy.
A move is a copy, a word at a time and then the remaining bytes, and a literal is written as its
encoded bytes.

A place computes its address into `RA`: a variable's offset or the pointer it holds, plus field
offsets and `i * size` for an element. A reference is a pointer. A borrow stores the address of
its place in an 8-byte slot, reads and writes through the reference go to the place itself, and
nothing is copied when the borrow begins or ends. A slice is the address of its first element,
and a reference to the pair `p[i], p[j]` is the addresses of its two elements. A callee's reference
parameter is one address or two by the callee's calling convention, `callConv`, which depends on
the callee alone. A reference call passes every parameter as one argument word, which the callee
keeps in a frame slot: an owned scalar's value, the address of a copy in the caller's block, or the
address of a reference's place. A parameter of two addresses is the address of a temporary in the
caller's block that holds them, and the callee copies the two addresses into its own block. These
words come after all the others, so only such parameters leave the C order of arguments.

In the value semantics, a borrow body or a callee hands back the final value of each `&mut`
reference, which is written back into the lender. The lowered code needs no write-back, because
the handed-back components must be the references themselves, so their bytes are already in
place. Only the result is written, which is what the tail mode `Tl` describes.

An extern call loads its word arguments into the slots from `REXT` and passes a slice of a byte
array as two words, its address and its length, so that the machine reads or writes the bytes in
place. A constructor copies each argument to its offset and writes the tag byte of a variant, and
`match` and `case` load the tag byte and compare it. `Result` is laid out as a sum with tag `0` for
an error and `1` for ok. A `Slots` cell has no tag, so `put` writes the cell and `take` copies it
out. A ghost has size `0`, so copying it emits no code. A constructor of at least `fillMin` bytes
that fills an array with a literal, or whose first argument is a variable in memory, writes those
bytes with a loop of 8-byte stores or copies instead of one store per word (`mkCode?`).

Each Core construct costs one tick, charged where `Exp.exec` charges it, so the Flat clock ends at
`exec`'s step count. The exceptions are the tick of a loop iteration, which is charged at the
start of the body when the condition holds and after the condition when it fails, and the loop of
a large constructor, whose iterations each charge the tick `words w` for the words they write while
the constructor's own tick charges the rest. Every path of
the linearized code that re-enters the body then passes a tick, which the instruction budget of
`select` relies on.


`Exp.memOk` decides the fragment that `lower` handles. It refuses the following constructs:

* a slice view used other than through its elements, except that it may be passed on whole by
  reference to a callee that uses it through its elements and, for `&mut`, hands it back with its
  occupancy unchanged;
* a slice of a non-contiguous place;
* `guard` on a place that cannot be checked at run time;
* `case` on a sum of more than 256 variants, since the tag is one byte;
* the pair `p[i], p[j]` under further selectors, and a reference to the pair used other than
  through its fields;
* a borrow body or callee whose handed-back values are not its references;
* a `&mut` slice borrow or callee whose body does not meet the hand-back condition `Exp.HB`;
* a reference call whose `&mut` argument goes through a `Slots` cell that an earlier argument on
  the same root may empty;
* a loop bound of `2^64` or more, an extern call with more than `FR - REXT` argument words, a slice
  of a non-contiguous array passed to an extern, and an extern call that writes a mutable slice
  together with another output buffer;
* a call of a C function, which the backends do not yet compile.
-/

namespace Millipede.Flat

/-- The Flat operation for a primitive, given one operand per argument: the tick, the operation
and its two operands. Booleans are the words `0` and `1`. -/
def primCode {ps : List Ty} {r : Ty} (p : Prim ps r) (as : List Operand) :
    Tick × BinOp × Operand × Operand :=
  let a := as.getD 0 (.imm 0)
  let b := as.getD 1 (.imm 0)
  match p with
  | .add => (.prim, .add, a, b)
  | .sub => (.prim, .sub, a, b)
  | .mul => (.prim, .mul, a, b)
  | .udiv => (.div, .udiv, a, b)
  | .umod => (.div, .umod, a, b)
  | .band => (.prim, .band, a, b)
  | .bor => (.prim, .bor, a, b)
  | .bxor => (.prim, .bxor, a, b)
  | .shl => (.prim, .shl, a, b)
  | .shr => (.prim, .shr, a, b)
  | .bnot => (.prim, .bxor, a, .imm 0xFFFFFFFFFFFFFFFF)
  | .eq => (.prim, .eq, a, b)
  | .ne => (.prim, .ne, a, b)
  | .ult => (.prim, .ult, a, b)
  | .ule => (.prim, .ule, a, b)
  | .ugt => (.prim, .ult, b, a)
  | .uge => (.prim, .ule, b, a)
  | .not => (.prim, .bxor, a, .imm 1)
  | .and => (.prim, .band, a, b)
  | .or => (.prim, .bor, a, b)
  | .beq => (.prim, .eq, a, b)
  | .zext8 => (.prim, .bor, a, .imm 0)
  | .trunc8 => (.prim, .band, a, .imm 0xFF)
  | .addNuw => (.prim, .add, a, b)
  | .subNuw => (.prim, .sub, a, b)
  | .mulNuw => (.prim, .mul, a, b)
  | .trunc8Nuw => (.prim, .band, a, .imm 0xFF)
  | .udivNz => (.div, .udiv, a, b)
  | .umodNz => (.div, .umod, a, b)
  | .addW => (.prim, .add, a, b)
  | .subW => (.prim, .sub, a, b)
  | .mulW => (.prim, .mul, a, b)
  | .divW => (.div, .udiv, a, b)
  | .modW => (.div, .umod, a, b)
  | .eqW => (.prim, .eq, a, b)
  | .neW => (.prim, .ne, a, b)
  | .ltW => (.prim, .ult, a, b)
  | .leW => (.prim, .ule, a, b)
  | .wordOfU64 => (.prim, .bor, a, .imm 0)
  | .wordToU64 => (.prim, .bor, a, .imm 0)
  | .wordOfU8 => (.prim, .bor, a, .imm 0)
  | .wordToU8 => (.prim, .band, a, .imm 0xFF)
  | .addWrap => (.prim, .add, a, b)
  | .subWrap => (.prim, .sub, a, b)
  | .mulWrap => (.prim, .mul, a, b)
  | .divWrap => (.div, .udiv, a, b)
  | .modWrap => (.div, .umod, a, b)
  | .wordOfU64Wrap => (.prim, .bor, a, .imm 0)
  | .wordToU8Wrap => (.prim, .band, a, .imm 0xFF)
  | .shrW => (.prim, .shr, a, b)
  | .bandW => (.prim, .band, a, b)

/-! ## Registers and constants -/

/-- The frame slot that holds the activation's base pointer. -/
abbrev BP : Nat := 0
/-- The scratch slot that holds a place's address. -/
abbrev RA : Nat := 1
/-- The scratch slot that holds the second element's address of a two-element place. -/
abbrev RB : Nat := 2
/-- The scratch slot that holds a byte or word being copied. -/
abbrev RT : Nat := 3
/-- The scratch slots that hold the operands of an operation. -/
abbrev RX : Nat := 4
abbrev RY : Nat := 5
/-- The scratch slot that holds a variable's address while a referenced value is copied. -/
abbrev RP : Nat := 6
/-- The first of the scratch slots that hold an extern's word arguments. -/
abbrev REXT : Nat := 7
/-- The number of fixed slots at the start of every activation's frame. -/
abbrev FR : Nat := 16

/-- The memory width of a scalar of `size` bytes, `w8` for one byte and `w64` otherwise. -/
def scalarWidth (size : Nat) : Width := if size = 1 then .w8 else .w64

/-- The word a scalar literal stands for, which is its encoded bytes decoded as a word. -/
def litWord {t : Ty} (v : t.carrier) : UInt64 := decodeLE (Data.encodeBytes v)

/-! ## Slot-resident types -/

/-- The most frame slots that one slot-resident value takes. -/
abbrev SLOT_CAP : Nat := 4

/-- The type is a one-word scalar, a 64-bit word or a byte. Primitives take and return values of
these types. -/
def _root_.Millipede.Ty.wordTy (t : Ty) : Bool :=
  match t.data.shape with
  | .word .w64 => true
  | .word .w8 => true
  | _ => false

mutual
/-- The shape contains no array and no `Slots`. -/
def _root_.Millipede.Shape.flat : Shape → Bool
  | .word _ => true
  | .prod fs => Shape.flatL fs
  | .sum vs => Shape.flatL vs
  | .array _ _ => false
  | .slots _ _ => false
  | .ghost => true
/-- Every shape of the list is flat. -/
def _root_.Millipede.Shape.flatL : List Shape → Bool
  | [] => true
  | s :: ss => s.flat && Shape.flatL ss
end

/-- The number of 64-bit words that hold a value's bytes, which is `⌈size / 8⌉`. A slot-resident
value takes this many frame slots. -/
def _root_.Millipede.Ty.slotN (t : Ty) : Nat := (t.size + 7) / 8

/-- The type can be slot-resident: its shape is flat, its size is one byte or one to `SLOT_CAP`
whole words, and its word count is at most `Shape.words` of its shape. Chunk `j` of its bytes is
bytes `8j` to `8j + 7`, moved by a `w64` access, or the single byte of a one-byte type, moved by a
`w8` access. -/
def _root_.Millipede.Ty.slotTy (t : Ty) : Bool :=
  t.data.shape.flat &&
    (t.size == 1 || (t.size % 8 == 0 && decide (0 < t.size) && decide (t.size ≤ 8 * SLOT_CAP))) &&
    decide (t.slotN ≤ t.data.shape.words)

/-- The payload is empty, or slot-resident and a whole number of words. -/
def _root_.Millipede.Ty.wordPay (p : Ty) : Bool := p.size == 0 || (p.slotTy && p.size % 8 == 0)

/-- A `Result ε α` that can be matched in frame slots. It is slot-resident, and its payloads are
whole words starting at the word after the tag, or both are empty. The tag is the low byte of the
first word. -/
def _root_.Millipede.Ty.slotSum (ε α : Ty) : Bool :=
  (Ty.result ε α).slotTy &&
    (payloadOff (Data.shape (Except ε.carrier α.carrier)) == 8 || (ε.size == 0 && α.size == 0)) &&
    ε.wordPay && α.wordPay

/-- The little-endian words of the first `n` 8-byte chunks of `B`. -/
def chunks (B : List UInt8) : Nat → List UInt64
  | 0 => []
  | n + 1 => decodeLE (B.take 8) :: chunks (B.drop 8) n

/-! ## Locations of variables -/

/-- Where a variable lives. `own o` holds its value at offset `o` from the base pointer, and
`ref o` holds the 8-byte address of its value at offset `o`, for a reference binder or parameter.
`ref2 o` holds two addresses at `o` and `o + 8`, those of the two elements of a borrowed pair
`p[i], p[j]`. `slot o k n` keeps the value in the `n` frame slots from `k`, as its bytes chunked
into little-endian words; the bytes from `o` that it would have had in memory are reserved but never
read or written. `aref o k` keeps the address of the referent in frame slot `k`, and the 8 bytes
at `o` are reserved but never read or written. -/
inductive Loc where
  | own (o : Nat)
  | ref (o : Nat)
  | ref2 (o : Nat)
  | slot (o k n : Nat)
  | aref (o k : Nat)
deriving DecidableEq, Repr

instance : Inhabited Loc := ⟨.own 0⟩

/-- The offset of a location's bytes in the activation's region. -/
def Loc.off : Loc → Nat
  | .own o => o
  | .ref o => o
  | .ref2 o => o
  | .slot o _ _ => o
  | .aref o _ => o

/-- The size of a location's bytes: the value's size, or 8 or 16 bytes for one or two addresses. -/
def Loc.size (t : Ty) : Loc → Nat
  | .own _ => t.size
  | .ref _ => 8
  | .ref2 _ => 16
  | .slot _ _ _ => t.size
  | .aref _ _ => 8

/-- The first frame slot of a slot-resident variable. -/
def Loc.slot? : Loc → Option Nat
  | .slot _ k _ => some k
  | _ => none

/-- The first frame slot that a location takes: a slot-resident variable's first slot, or the slot
that holds a referent's address. -/
def Loc.base? : Loc → Option Nat
  | .slot _ k _ => some k
  | .aref _ k => some k
  | _ => none

/-- The number of frame slots of a location: its value's words when it is slot-resident, one for
the address of `aref`, and `0` otherwise. -/
def Loc.nw : Loc → Nat
  | .slot _ _ n => n
  | .aref _ _ => 1
  | _ => 0

/-- Frame slot `x` is one of the location's slots. -/
def Loc.holds (l : Loc) (x : Nat) : Bool :=
  match l with
  | .slot _ k n => decide (k ≤ x) && decide (x < k + n)
  | .aref _ k => decide (x = k)
  | _ => false

/-- The variable is slot-resident. -/
def Loc.isSlot (l : Loc) : Bool := l.slot?.isSome

/-- The variable's frame slot holds the address of its referent. -/
def Loc.isAref : Loc → Bool
  | .aref _ _ => true
  | _ => false

/-- The number of frame slots that the slot-resident variables of a context take, so the next one
starts at slot `FR + slotsIn locs`. -/
def slotsIn : List Loc → Nat
  | [] => 0
  | l :: locs => l.nw + slotsIn locs

/-! ## Byte copies -/

/-- Copy `len` bytes from `sb + so` to `db + d` through `RT`, eight bytes at a time and then the
remaining bytes one at a time. The two ranges never overlap. -/
def copyB (sb : Operand) (so : Nat) (db : Operand) (d : Nat) : Nat → Stmt
  | 0 => .skip
  | len + 8 =>
    .seq (.load .w64 RT sb (UInt64.ofNat so))
      (.seq (.store .w64 db (UInt64.ofNat d) (.slot RT)) (copyB sb (so + 8) db (d + 8) len))
  | len + 1 =>
    .seq (.load .w8 RT sb (UInt64.ofNat so))
      (.seq (.store .w8 db (UInt64.ofNat d) (.slot RT)) (copyB sb (so + 1) db (d + 1) len))

/-- Write constant bytes at `db + d`, one at a time. -/
def writeB1 (db : Operand) (d : Nat) : List UInt8 → Stmt
  | [] => .skip
  | b :: bs => .seq (.store .w8 db (UInt64.ofNat d) (.imm b.toUInt64)) (writeB1 db (d + 1) bs)

/-- Write constant bytes at `db + d`, eight bytes at a time as one little-endian word and the
remaining bytes one at a time. -/
def writeB (db : Operand) (d : Nat) : List UInt8 → Stmt
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs =>
    .seq (.store .w64 db (UInt64.ofNat d) (.imm (decodeLE [b0, b1, b2, b3, b4, b5, b6, b7])))
      (writeB db (d + 8) bs)
  | [] => .skip
  | [b0] => writeB1 db d [b0]
  | [b0, b1] => writeB1 db d [b0, b1]
  | [b0, b1, b2] => writeB1 db d [b0, b1, b2]
  | [b0, b1, b2, b3] => writeB1 db d [b0, b1, b2, b3]
  | [b0, b1, b2, b3, b4] => writeB1 db d [b0, b1, b2, b3, b4]
  | [b0, b1, b2, b3, b4, b5] => writeB1 db d [b0, b1, b2, b3, b4, b5]
  | [b0, b1, b2, b3, b4, b5, b6] => writeB1 db d [b0, b1, b2, b3, b4, b5, b6]

/-- `n` copies of the bytes `B`, one after another. -/
abbrev reps (n : Nat) (B : List UInt8) : List UInt8 := (List.replicate n B).flatten

/-- The `while` part of `wordLoop`. -/
abbrev wordWhile (k w : Nat) (B : Stmt) : Stmt :=
  .while (.bin .ult RX (.slot RA) (.imm (UInt64.ofNat (8 * k)))) (.slot RX)
    (.seq (.tick (.words w))
      (.seq (.bin .add RB (.slot BP) (.slot RA)) (.seq B (.bin .add RA (.slot RA) (.imm 8)))))

/-- A loop over `k` words of the activation: the byte offset `8 j` counts up in `RA`, `RB` holds
the base pointer plus `8 j`, and each iteration charges the tick `words w` and runs `B`. -/
abbrev wordLoop (k w : Nat) (B : Stmt) : Stmt := .seq (.mov RA (.imm 0)) (wordWhile k w B)

/-- Store the word `P` at offsets `d, d + 8, …, d + 8 (k - 1)` from the base pointer, each
iteration charging `words w`. -/
abbrev fillLoop (d k : Nat) (P : UInt64) (w : Nat) : Stmt :=
  wordLoop k w (.store .w64 (.slot RB) (UInt64.ofNat d) (.imm P))

/-- Copy `k` words from offset `so` to offset `dd`, both from the base pointer, each iteration
charging `words w`. The two ranges do not overlap. -/
abbrev copyLoop (so dd k w : Nat) : Stmt :=
  wordLoop k w (.seq (.load .w64 RT (.slot RB) (UInt64.ofNat so))
    (.store .w64 (.slot RB) (UInt64.ofNat dd) (.slot RT)))

/-- Copy bytes within the activation, both offsets counted from the base pointer. -/
abbrev copyM (so d len : Nat) : Stmt := copyB (.slot BP) so (.slot BP) d len

/-- Load the address of a variable at location `l` into slot `x`. -/
def varAddr (l : Loc) (x : Nat) : Stmt :=
  match l with
  | .own o | .slot o _ _ => .bin .add x (.slot BP) (.imm (UInt64.ofNat o))
  | .ref o => .load .w64 x (.slot BP) (UInt64.ofNat o)
  | .ref2 o => .load .w64 x (.slot BP) (UInt64.ofNat o)
  | .aref _ k => .mov x (.slot k)

/-! ## Frame slots of slot-resident values -/

/-- Load `n` chunks of width `w` from `b + o, b + o + 8, …` into slots `k, k + 1, …`. -/
def ldSlots (w : Width) (k : Nat) (b : Operand) (o : Nat) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (.load w k b (UInt64.ofNat o)) (ldSlots w (k + 1) b (o + 8) n)

/-- Store `n` chunks of width `w` from slots `k, k + 1, …` at `b + o, b + o + 8, …`. -/
def stSlots (w : Width) (b : Operand) (o k : Nat) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (.store w b (UInt64.ofNat o) (.slot k)) (stSlots w b (o + 8) (k + 1) n)

/-- Copy the `n` slots from `k'` to the slots from `k`, in increasing order. -/
def movSlots (k k' : Nat) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (.mov k (.slot k')) (movSlots (k + 1) (k' + 1) n)

/-- Write the words `vs` to slots `k, k + 1, …`. -/
def immSlots (k : Nat) : List UInt64 → Stmt
  | [] => .skip
  | v :: vs => .seq (.mov k (.imm v)) (immSlots (k + 1) vs)

/-- Write the value of an atom at offset `d`. -/
def atomTo {varTypes : List Ty} {t : Ty} : Atom varTypes t → List Loc → Nat → Stmt
  | .var m, locs, d =>
    match locs.getD m.idx default with
    | .own o => copyM o d t.size
    | .ref o => .seq (.load .w64 RP (.slot BP) (UInt64.ofNat o)) (copyB (.slot RP) 0 (.slot BP) d t.size)
    | .ref2 o => .seq (.load .w64 RP (.slot BP) (UInt64.ofNat o)) (copyB (.slot RP) 0 (.slot BP) d t.size)
    | .slot _ k n => stSlots (scalarWidth t.size) (.slot BP) d k n
    | .aref _ k => copyB (.slot k) 0 (.slot BP) d t.size
  | .lit v, _, d => writeB (.slot BP) d (Data.encodeBytes v)

/-- Load a one-word scalar atom, of type `U64`, `U8` or `Bool`, into slot `x` as a word. -/
def atomWord {varTypes : List Ty} {t : Ty} : Atom varTypes t → List Loc → Nat → Stmt
  | .var m, locs, x =>
    match locs.getD m.idx default with
    | .own o => .load (scalarWidth t.size) x (.slot BP) (UInt64.ofNat o)
    | .ref o => .seq (.load .w64 x (.slot BP) (UInt64.ofNat o)) (.load (scalarWidth t.size) x (.slot x) 0)
    | .ref2 o => .seq (.load .w64 x (.slot BP) (UInt64.ofNat o)) (.load (scalarWidth t.size) x (.slot x) 0)
    | .slot _ k _ => .mov x (.slot k)
    | .aref _ k => .load (scalarWidth t.size) x (.slot k) 0
  | .lit v, _, x => .mov x (.imm (litWord v))

/-- Load the words of an atom of slot-resident type into the `cnt` slots from `x`, from memory,
from its variable's slots, or from a literal. The caller passes `t.slotN` as `cnt`, which keeps
the frame bound of the code syntactic. -/
def atomSlots {varTypes : List Ty} {t : Ty} : Atom varTypes t → List Loc → Nat → Nat → Stmt
  | .var m, locs, x, cnt =>
    match locs.getD m.idx default with
    | .own o => ldSlots (scalarWidth t.size) x (.slot BP) o cnt
    | .ref o => .seq (.load .w64 RP (.slot BP) (UInt64.ofNat o))
        (ldSlots (scalarWidth t.size) x (.slot RP) 0 cnt)
    | .ref2 o => .seq (.load .w64 RP (.slot BP) (UInt64.ofNat o))
        (ldSlots (scalarWidth t.size) x (.slot RP) 0 cnt)
    | .slot _ k n => movSlots x k (min n cnt)
    | .aref _ k => .seq (.mov RP (.slot k)) (ldSlots (scalarWidth t.size) x (.slot RP) 0 cnt)
  | .lit v, _, x, cnt => immSlots x (chunks (Data.encodeBytes v) cnt)

/-- The first frame slot of an atom that is a slot-resident variable. -/
def _root_.Millipede.Atom.slotOf {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) : Option Nat :=
  match a with
  | .var m => (locs.getD m.idx default).slot?
  | .lit _ => none

/-- The frame slot that holds the referent's address of an atom that is a variable at `aref`. -/
def _root_.Millipede.Atom.arefOf {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) : Option Nat :=
  match a with
  | .var m => match locs.getD m.idx default with
    | .aref _ k => some k
    | _ => none
  | .lit _ => none

/-- The number of frame slots of an atom's variable, which is `0` for a literal or a variable in
memory. -/
def _root_.Millipede.Atom.slotNw {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) : Nat :=
  match a with
  | .var m => (locs.getD m.idx default).nw
  | .lit _ => 0

/-- Copy an atom's words to the slots from `x`. When its variable's slots straddle `x` from below,
the copy goes through the scratch slots from `REXT`, because a forward copy would overwrite its
later words before reading them. -/
def atomSlotsS {varTypes : List Ty} {t : Ty} (a : Atom varTypes t) (locs : List Loc) (x cnt : Nat) : Stmt :=
  match a.slotOf locs with
  | some k => if x ≤ k ∨ k + cnt ≤ x then atomSlots a locs x cnt
      else .seq (atomSlots a locs REXT cnt) (movSlots x REXT cnt)
  | none => atomSlots a locs x cnt

/-! ## Layout helpers -/

/-- The offset of the field that a lens selects in its structure's shape. -/
def lensOff {s t : Ty} (l : Lens s t) : Nat :=
  match s.data.shape with
  | .prod fs => Shape.fieldOffset fs l.index
  | _ => 0

/-- The offsets of values of the types `ps` laid out one after another from `o`. -/
def paramOffs : List Ty → Nat → List Nat
  | [], _ => []
  | t :: ts, o => o :: paramOffs ts (o + t.size)

/-- The size of values of the types `ps` laid out one after another. -/
def ctxSize : List Ty → Nat
  | [] => 0
  | t :: ts => t.size + ctxSize ts

/-- The plan of a constructor: one list of offsets per argument, and the tag it writes when it
builds a variant. The offsets come from the target type's shape, and an argument of a `fill` is
copied to every element. -/
def _root_.Millipede.Ctor.plan {ps : List Ty} {t : Ty} (c : Ctor ps t) : List (List Nat) × Option Nat :=
  planOf ps t c.kind

/-- The rest mode of a split, from the shapes. -/
def _root_.Millipede.Split.mode {t p q : Ty} (_sp : Split t p q) : RestMode :=
  match t.data.shape, q.data.shape with
  | .sum vs, .sum vs' => if vs.length ≤ 2 then .payload
      else if vs'.length = vs.length then .whole
      else .retag (Shape.payloadOffset vs') (Shape.sizeMax vs')
  | _, _ => .payload

/-- A `case` that can be taken apart in frame slots. The scrutinee is slot-resident, and the
tested variant's payload and the rest are each empty or whole words starting at the word after the
tag. The rest is either the other payload or the whole value; a renumbered rest is built in
memory instead. The tag is the low byte of the first word. -/
def _root_.Millipede.Split.slotOk {t p q : Ty} (sp : Split t p q) : Bool :=
  t.slotTy && p.wordPay && (p.size == 0 || payloadOff t.data.shape == 8) &&
    match sp.mode with
    | .payload => q.wordPay && (q.size == 0 || payloadOff t.data.shape == 8)
    | .whole => q.slotTy
    | .retag _ _ => false

/-- The slot of a slot-resident scrutinee at which a `case`'s rest starts: the first slot when
the rest is the whole value, the slot after the tag when it is the other payload. -/
def _root_.Millipede.Split.restOff {t p q : Ty} (sp : Split t p q) : Nat :=
  if sp.mode = .whole then 0 else 1

/-! ## Places -/

/-- `RA := RA + i * size`, the address of element `i` of the array or `Slots` at `RA`. -/
def elemAddr {varTypes : List Ty} (i : Atom varTypes .usize) (locs : List Loc) (size : Nat) : Stmt :=
  .seq (atomWord i locs RX)
    (.seq (.bin .mul RX (.slot RX) (.imm (UInt64.ofNat size))) (.bin .add RA (.slot RA) (.slot RX)))

/-- After code `b` that puts a base address in `RA`, put the address of element `i` in `RA` and
that of element `j` in `RB`, for the pair `p[i], p[j]`. -/
def pairAddrCode {varTypes : List Ty} (b : Stmt) (i j : Atom varTypes .usize) (locs : List Loc) (size : Nat) : Stmt :=
  .seq b (.seq (.mov RB (.slot RA)) (.seq (elemAddr i locs size)
    (.seq (atomWord j locs RX) (.seq (.bin .mul RX (.slot RX) (.imm (UInt64.ofNat size)))
      (.bin .add RB (.slot RB) (.slot RX))))))

/-- Store the two addresses in `RA`, `RB` at offsets `n`, `n + 8`. -/
def pairStore (n : Nat) : Stmt :=
  .seq (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RA))
    (.store .w64 (.slot BP) (UInt64.ofNat (n + 8)) (.slot RB))

/-- The slot of a place that is a variable at a two-address location `Loc.ref2`. -/
def _root_.Millipede.Place.loc2 {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) : Option Nat :=
  match p with
  | .var m =>
    match locs.getD m.idx default with
    | .ref2 o => some o
    | _ => none
  | _ => none

/-- Compute the address of a place into `RA`. For a slice this is the address of its first
element, and for the pair `p[i], p[j]` the address of element `i` goes into `RA` and that of
element `j` into `RB`. A field of a variable at a `Loc.ref2` location is the address its slot holds
for that field. -/
def placeAddr {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Loc → Stmt
  | _, .var m, locs => varAddr (locs.getD m.idx default) RA
  | _, .field p l, locs =>
    match p.loc2 locs with
    | some o => .load .w64 RA (.slot BP) (UInt64.ofNat (if l.index = 0 then o else o + 8))
    | none => .seq (placeAddr p locs) (.bin .add RA (.slot RA) (.imm (UInt64.ofNat (lensOff l))))
  | _, .index (t := t) (dflt := _) p i, locs => .seq (placeAddr p locs) (elemAddr i locs t.size)
  | _, .slot (t := t) (dflt := _) p i, locs => .seq (placeAddr p locs) (elemAddr i locs t.size)
  | _, .range (t := t) p lo _, locs => .seq (placeAddr p locs) (elemAddr lo locs t.size)
  | _, .pair2 (t := t) (dflt := _) p i j, locs => pairAddrCode (placeAddr p locs) i j locs t.size
  | _, .rangeS (t := t) m lo _, locs => .seq (varAddr (locs.getD m.idx default) RA) (elemAddr lo locs t.size)
  | _, .pair2S (t := t) (dflt := _) m i j, locs =>
    pairAddrCode (varAddr (locs.getD m.idx default) RA) i j locs t.size

/-- The address of a place for one access, as code that puts a base address in `RA` and a
displacement to add to it. A field adds its offset to the displacement, so an access to a field
needs no addition of its own. -/
def placeAddrD {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Loc → Stmt × Nat
  | _, .var m, locs => (placeAddr (.var m) locs, 0)
  | _, .field p l, locs =>
    match p.loc2 locs with
    | some _ => (placeAddr (.field p l) locs, 0)
    | none => ((placeAddrD p locs).1, (placeAddrD p locs).2 + lensOff l)
  | _, .index (t := t) (dflt := _) p i, locs =>
    (.seq (placeAddrD p locs).1 (elemAddr i locs t.size), (placeAddrD p locs).2)
  | _, .slot (t := t) (dflt := _) p i, locs =>
    (.seq (placeAddrD p locs).1 (elemAddr i locs t.size), (placeAddrD p locs).2)
  | _, .range p lo len, locs => (placeAddr (.range p lo len) locs, 0)
  | _, .pair2 (dflt := dflt) p i j, locs => (placeAddr (.pair2 (dflt := dflt) p i j) locs, 0)
  | _, .rangeS m lo len, locs => (placeAddr (.rangeS m lo len) locs, 0)
  | _, .pair2S (dflt := dflt) m i j, locs => (placeAddr (.pair2S (dflt := dflt) m i j) locs, 0)

/-- The size of the slot that a borrow of a place takes: one address, which for a slice is that
of its first element, or two for the pair `p[i], p[j]`. A slice's length is not stored, because
the code reaches a slice only through its elements and the obligations bound their indices. -/
def _root_.Millipede.Place.slotW {varTypes : List Ty} : {t : Ty} → Place varTypes t → Nat
  | _, .pair2 (dflt := _) _ _ _ => 16
  | _, .pair2S (dflt := _) _ _ _ => 16
  | _, _ => 8

/-- Store the reference to a place, whose address is in `RA`, at offset `n`. The pair
`p[i], p[j]` also stores the address of element `j` from `RB` at `n + 8`. -/
def refStore {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Loc → Nat → Stmt
  | _, .pair2 (dflt := _) _ _ _, _, n => pairStore n
  | _, .pair2S (dflt := _) _ _ _, _, n => pairStore n
  | _, _, _, n => .store .w64 (.slot BP) (UInt64.ofNat n) (.slot RA)

/-- The location of a reference binder or parameter for a place whose slot is at `o`: two
addresses for the pair `p[i], p[j]`, one otherwise. -/
def _root_.Millipede.Place.refLoc {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (o : Nat) : Loc :=
  match p with
  | .pair2 (dflt := _) _ _ _ => .ref2 o
  | .pair2S (dflt := _) _ _ _ => .ref2 o
  | _ => .ref o

/-- The location of the variable that the place is, when it is a whole variable that is owned in
memory or a reference. A borrow of such a place is bound at that location. -/
def _root_.Millipede.Place.alias? {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) :
    Option Loc :=
  match p with
  | .var m => match locs.getD m.idx default with
    | .own o => some (.own o)
    | .ref o => some (.ref o)
    | _ => none
  | _ => none

/-- The location of the binder of a borrow of a place whose slot would be at `o`. A borrow of a
whole variable that is owned or a reference shares the variable's location, so the binder's
accesses are the lender's and nothing is stored when the borrow begins. Any other borrow is a
reference whose slot is at `o`. -/
def _root_.Millipede.Place.bindLoc {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (o : Nat) :
    Loc :=
  match p.alias? locs with
  | some l => l
  | none => p.refLoc o

/-- The code that begins a borrow: nothing when the binder shares the lender's location, and
otherwise the place's address stored in the binder's slot at `n`. -/
def borrowSet {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (n : Nat) : Stmt :=
  match p.alias? locs with
  | some _ => .skip
  | none => .seq (placeAddr p locs) (refStore p locs n)

/-- The place is the pair of elements `p[i], p[j]`. -/
def _root_.Millipede.Place.isPair2 {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .pair2 (dflt := _) _ _ _ => true
  | _, .pair2S (dflt := _) _ _ _ => true
  | _, _ => false

/-- The place is a slice. -/
def _root_.Millipede.Place.isRange {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .range _ _ _ => true
  | _, .rangeS _ _ _ => true
  | _, _ => false


/-- The place is contiguous: it has no slice selector and is not a pair of two elements. -/
def _root_.Millipede.Place.contig {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => true
  | _, .field p _ => p.contig
  | _, .index (dflt := _) p _ => p.contig
  | _, .slot (dflt := _) p _ => p.contig
  | _, _ => false

/-- The place can be borrowed by one address: it is contiguous, or a slice of a contiguous place. -/
def _root_.Millipede.Place.borrowOk {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .range p _ _ => p.contig
  | _, .rangeS _ _ _ => true
  | _, p => p.contig

/-- The place can be borrowed by reference: it is contiguous, a slice of a contiguous place, or
the pair `p[i], p[j]` of a contiguous `p`. -/
def _root_.Millipede.Place.refOk {varTypes : List Ty} {t : Ty} (p : Place varTypes t) : Bool :=
  match p with
  | .pair2 (dflt := _) q _ _ => q.contig
  | .pair2S (dflt := _) _ _ _ => true
  | p => p.borrowOk

/-- The place can be lowered: it is contiguous, or the pair `p[i], p[j]` of a contiguous `p`. -/
def _root_.Millipede.Place.memOk {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .pair2 (dflt := _) p _ _ => p.contig
  | _, p => p.contig

/-- Copy the value of a place to offset `d`. -/
def placeRead {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Loc → Nat → Stmt
  | _, .pair2 (t := t) (dflt := _) p i j, locs, d =>
    .seq (placeAddr p locs) (.seq (.mov RB (.slot RA))
      (.seq (atomWord i locs RX) (.seq (.bin .mul RX (.slot RX) (.imm (UInt64.ofNat t.size)))
      (.seq (.bin .add RA (.slot RA) (.slot RX))
      (.seq (copyB (.slot RA) 0 (.slot BP) d t.size)
      (.seq (atomWord j locs RX) (.seq (.bin .mul RX (.slot RX) (.imm (UInt64.ofNat t.size)))
      (.seq (.bin .add RB (.slot RB) (.slot RX))
        (copyB (.slot RB) 0 (.slot BP) (d + fieldOff (Data.shape (t.carrier × t.carrier)) 1) t.size)))))))))
  | t, p, locs, d => .seq (placeAddrD p locs).1 (copyB (.slot RA) (placeAddrD p locs).2 (.slot BP) d t.size)

/-- Copy the value at offset `src` into a place. For `p[i], p[j]` both element addresses are
computed before either element is written, because an index variable may live inside the array's
root variable, and Core evaluates both indices before the update. -/
def placeWrite {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Loc → Nat → Stmt
  | _, .pair2 (t := t) (dflt := _) p i j, locs, src =>
    .seq (placeAddr p locs) (.seq (.mov RB (.slot RA))
      (.seq (atomWord i locs RX) (.seq (.bin .mul RX (.slot RX) (.imm (UInt64.ofNat t.size)))
      (.seq (.bin .add RA (.slot RA) (.slot RX))
      (.seq (atomWord j locs RX) (.seq (.bin .mul RX (.slot RX) (.imm (UInt64.ofNat t.size)))
      (.seq (.bin .add RB (.slot RB) (.slot RX))
      (.seq (copyB (.slot BP) src (.slot RA) 0 t.size)
        (copyB (.slot BP) (src + fieldOff (Data.shape (t.carrier × t.carrier)) 1) (.slot RB) 0 t.size)))))))))
  | t, p, locs, src => .seq (placeAddrD p locs).1 (copyB (.slot BP) src (.slot RA) (placeAddrD p locs).2 t.size)

/-- Write an atom over a place in memory. An atom in frame slots or a literal is stored straight at
the place's address. Any other atom, and any atom written to a pair of elements, is first copied
to offset `n` and from there over the place, because its bytes may overlap the place's. -/
def assignW {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (a : Atom varTypes t) (locs : List Loc) (n : Nat) : Stmt :=
  match p.isPair2, a with
  | false, .var m =>
    match locs.getD m.idx default with
    | .slot _ k nw =>
      .seq (placeAddrD p locs).1 (stSlots (scalarWidth t.size) (.slot RA) (placeAddrD p locs).2 k nw)
    | _ => .seq (atomTo a locs n) (placeWrite p locs n)
  | false, .lit v => .seq (placeAddrD p locs).1 (writeB (.slot RA) (placeAddrD p locs).2 (Data.encodeBytes v))
  | true, _ => .seq (atomTo a locs n) (placeWrite p locs n)

/-- Compute `Place.check` into `RY` as `1` or `0`. The result is `none` when a selector cannot be
checked at run time, such as a `Slots` cell, which has no tag, or when an array's length does not
fit a word. -/
def placeCheck {varTypes : List Ty} : {t : Ty} → Place varTypes t → List Loc → Option Stmt
  | _, .var _, _ => some (.mov RY (.imm 1))
  | _, .field p _, locs => placeCheck p locs
  | _, .index (n := n) (dflt := _) p i, locs =>
    if n < UInt64.size then (placeCheck p locs).map fun c =>
    .seq c (.seq (atomWord i locs RX) (.seq (.bin .ult RX (.slot RX) (.imm (UInt64.ofNat n)))
      (.bin .band RY (.slot RY) (.slot RX))))
    else none
  | _, .pair2 (n := n) (dflt := _) p i j, locs =>
    if n < UInt64.size then (placeCheck p locs).map fun c =>
    .seq c (.seq (atomWord i locs RX) (.seq (.bin .ult RX (.slot RX) (.imm (UInt64.ofNat n)))
      (.seq (.bin .band RY (.slot RY) (.slot RX))
      (.seq (atomWord j locs RX) (.seq (.bin .ult RX (.slot RX) (.imm (UInt64.ofNat n)))
      (.seq (.bin .band RY (.slot RY) (.slot RX))
      (.seq (atomWord i locs RX) (.seq (atomWord j locs RT) (.seq (.bin .ne RX (.slot RX) (.slot RT))
        (.bin .band RY (.slot RY) (.slot RX)))))))))))
    else none
  | _, .range (n := n) p lo len, locs =>
    -- `lo + len ≤ n` without overflow: `lo ≤ n` and `len ≤ n - lo`
    if n < UInt64.size then (placeCheck p locs).map fun c =>
    .seq c (.seq (atomWord lo locs RX) (.seq (.bin .ule RT (.slot RX) (.imm (UInt64.ofNat n)))
      (.seq (.bin .band RY (.slot RY) (.slot RT))
      (.seq (.bin .sub RX (.imm (UInt64.ofNat n)) (.slot RX))
      (.seq (atomWord len locs RT) (.seq (.bin .ule RX (.slot RT) (.slot RX))
        (.bin .band RY (.slot RY) (.slot RX))))))))
    else none
  | _, _, _ => none

/-! ## Extern arguments -/

/-- The C field of the Flat call of extern `sig`: `none` for a system call, and for a C function
its declared stack in bytes, or `0` when the declaration gives none. -/
def _root_.Millipede.ExtSig.flatC (sig : ExtSig) : Option Nat := sig.cExt.map fun x => x.stack.getD 0

/-- The Flat call counts the stack that Core counts at the call. -/
@[simp] theorem _root_.Millipede.ExtSig.cCallStack_flatC (sig : ExtSig) : cCallStack sig.flatC = sig.cStack := by
  unfold ExtSig.flatC ExtSig.cStack; cases sig.cExt <;> rfl

/-- What `extArgs` produces for the arguments of one extern call. This is data, the lowering's
output. -/
structure ExtArgsOut where
  /-- the code that loads the argument words into their slots -/
  code : Stmt
  /-- the call record: one entry per argument, which the extern call reads -/
  record : List ExtArg

/-- Load the arguments of an extern call into `REXT, REXT + 1, …` and build its call record. A
word takes one slot, and a slice `a[lo..lo+len]` takes two, the address of element `lo` and the
length. -/
def extArgs {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → List Loc → Nat → ExtArgsOut
  | _, .nil, _, _ => ⟨.skip, []⟩
  | _, .word a as, locs, x =>
    let rest := extArgs as locs (x + 1)
    ⟨.seq (atomWord a locs x) rest.code, .word (.slot x) :: rest.record⟩
  | _, .bufIn (.const bs) as, locs, x =>
    let rest := extArgs as locs x
    ⟨rest.code, .bytes bs :: rest.record⟩
  | _, .bufIn (.slice a lo len) as, locs, x =>
    let rest := extArgs as locs (x + 2)
    ⟨.seq (sliceArg a lo len locs x) rest.code, .mem (.slot x) (.slot (x + 1)) :: rest.record⟩
  | _, .bufOut (cap := c) as, locs, x =>
    let rest := extArgs as locs x
    ⟨rest.code, .out c :: rest.record⟩
  | _, .sliceOut a lo cap as, locs, x =>
    let rest := extArgs as locs (x + 2)
    ⟨.seq (sliceArg a lo cap locs x) rest.code, .outMem (.slot x) (.slot (x + 1)) :: rest.record⟩
  | _, .wordOut p as, locs, x =>
    let rest := extArgs as locs (x + 1)
    ⟨.seq (.seq (placeAddr p locs) (.mov x (.slot RA))) rest.code, .wordOut (.slot x) :: rest.record⟩
where
  /-- The address of element `lo` of the byte array `a` into slot `x`, and the length into
  `x + 1`. -/
  sliceArg {n : Nat} (a : Place varTypes (.arr .u8 n)) (lo len : Atom varTypes .usize) (locs : List Loc) (x : Nat) :
      Stmt :=
    .seq (placeAddr (.range a lo len) locs) (.seq (.mov x (.slot RA)) (atomWord len locs (x + 1)))

/-- The number of argument slots of an extern call, where a slice takes two. -/
def _root_.Millipede.EArgs.wordCount {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Nat
  | _, .nil => 0
  | _, .word _ as => as.wordCount + 1
  | _, .bufIn (.const _) as => as.wordCount
  | _, .bufIn (.slice _ _ _) as => as.wordCount + 2
  | _, .bufOut as => as.wordCount
  | _, .sliceOut _ _ _ as => as.wordCount + 2
  | _, .wordOut _ as => as.wordCount + 1

/-- The array places of the slices can be lowered, so each is contiguous. -/
def _root_.Millipede.EArgs.memOk {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.memOk
  | _, .bufIn (.const _) as => as.memOk
  | _, .bufIn (.slice a _ _) as => a.contig && as.memOk
  | _, .bufOut as => as.memOk
  | _, .sliceOut a _ _ as => a.contig && as.memOk
  | _, .wordOut p as => p.contig && as.memOk

/-- The call has no `bufOut` output buffer. -/
def _root_.Millipede.EArgs.noBufOut {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.noBufOut
  | _, .bufIn _ as => as.noBufOut
  | _, .bufOut _ => false
  | _, .sliceOut _ _ _ as => as.noBufOut
  | _, .wordOut _ as => as.noBufOut

/-- The only output buffer is one mutable slice, into which the machine writes the reply's bytes. -/
def _root_.Millipede.EArgs.oneOut {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => false
  | _, .word _ as => as.oneOut
  | _, .bufIn _ as => as.oneOut
  | _, .bufOut _ => false
  | _, .sliceOut _ _ _ as => as.noOut && as.noBufOut
  | _, .wordOut _ _ => false

/-- The only output is one U64 place, which receives the second result word of a C function. -/
def _root_.Millipede.EArgs.hiOut {varTypes : List Ty} : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => false
  | _, .word _ as => as.hiOut
  | _, .bufIn _ as => as.hiOut
  | _, .bufOut _ => false
  | _, .sliceOut _ _ _ _ => false
  | _, .wordOut _ as => as.noOut && as.noBufOut

/-- The outputs of an `extMut` call that the lowering handles: exactly one mutable slice, or, for
a C function, exactly one U64 place for its second result word. -/
def _root_.Millipede.ExtSig.mutOk {varTypes : List Ty} (sig : ExtSig) (args : EArgs varTypes sig.params) :
    Bool :=
  args.oneOut || (args.hiOut && sig.cExt.isSome)

/-! ## Constructors and calls -/

/-- Copy each argument atom to its offsets, counted from `d`. -/
def argsTo {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → List (List Nat) → List Loc → Nat → Stmt
  | _, .nil, _, _, _ => .skip
  | _, .cons _ as, [], locs, d => argsTo as [] locs d
  | _, .cons a as, os :: oss, locs, d =>
    .seq (os.foldr (fun o c => .seq (atomTo a locs (d + o)) c) .skip) (argsTo as oss locs d)

/-- The smallest constructed value, in bytes, that a fill loop writes. -/
abbrev fillMin : Nat := 64

/-- The code of a constructor that fills an array of `n` elements of `s` bytes with a literal `B`,
written at `d` by a loop, or `none` when the constructor is not such a fill. The element size
divides 8, the elements are `s` bytes apart and fill the whole value, which is at least `fillMin`
bytes and below `2^64`. The loop stores the word of `8 / s` elements `k = n s / 8` times, each
iteration paying `w = 8 / s` elements' words, the bytes after the last full word are stored one word
or byte at a time, and the constructor's tick pays the rest of its charge `W`. -/
def fillCode? {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) (d W : Nat) :
    Option Stmt :=
  match args with
  | .nil => none
  | .cons (t := e) a _ =>
    match a with
    | .var _ => none
    | .lit v =>
      let B := Data.encodeBytes v
      let s := B.length
      match c.plan with
      | ([os], none) =>
        let n := os.length
        let k := n * s / 8
        let w := 8 / s * e.data.shape.words
        if 0 < s ∧ 8 % s = 0 ∧ os = (List.range n).map (· * s) ∧ t.size = n * s ∧
            fillMin ≤ n * s ∧ k * w ≤ W ∧ n * s < UInt64.size then
          some (.seq (.tick (.ctor (W - k * w))) (.seq (fillLoop d k (decodeLE (reps (8 / s) B)) w)
            (writeB (.slot BP) (d + 8 * k) (reps (n - k * (8 / s)) B))))
        else none
      | _ => none

/-- The first argument that is a variable in the activation's memory, placed once, of at least
`fillMin` bytes, a multiple of 8 and below `2^64`: its index, its variable's offset, its offset in
the constructed value and its size. -/
def bigVar? {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → List (List Nat) → List Loc →
    Option (Nat × Nat × Nat × Nat)
  | _, .nil, _, _ => none
  | _, .cons _ _, [], _ => none
  | _, .cons (t := e) a as, os :: oss, locs =>
    let here : Option (Nat × Nat × Nat × Nat) :=
      match a, os with
      | .var m, [o1] =>
        match locs.getD m.idx default with
        | .own o =>
          if e.size % 8 = 0 ∧ fillMin ≤ e.size ∧ e.size < UInt64.size then some (0, o, o1, e.size)
          else none
        | _ => none
      | _, _ => none
    match here with
    | some r => some r
    | none => (bigVar? as oss locs).map fun (j, o, o1, sz) => (j + 1, o, o1, sz)

/-- The code of a constructor with a large argument found by `bigVar?`: a loop copies its `k`
words, each iteration paying one word, and `argsTo` copies the other arguments. The constructor's
tick pays the rest of its charge `W`. It is `none` for any other constructor. -/
def copyCode? {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) (locs : List Loc)
    (d W : Nat) : Option Stmt :=
  match c.plan with
  | (oss, none) =>
    match bigVar? args oss locs with
    | some (j, o, o1, sz) =>
      if sz / 8 * 1 ≤ W then
        some (.seq (.tick (.ctor (W - sz / 8 * 1)))
          (.seq (copyLoop o (d + o1) (sz / 8) 1) (argsTo args (oss.set j []) locs d)))
      else none
    | none => none
  | _ => none

/-- The loop code of a large constructor, a fill or a copy, or `none`. -/
def mkCode? {varTypes ps : List Ty} {t : Ty} (c : Ctor ps t) (args : Args varTypes ps) (locs : List Loc)
    (d W : Nat) : Option Stmt :=
  match fillCode? c args d W with
  | some s => some s
  | none => copyCode? c args locs d W

/-- Pass the arguments of a plain call, parameter number `j` first. A word parameter's word goes
into the scratch slot `REXT + j`. Any other argument is copied into a temporary at offset `d` of the
caller's region, and the temporary's address goes into `REXT + j`, so the callee receives a pointer
to a copy that the caller owns. -/
def argsPass {varTypes : List Ty} (wp : Nat → Bool) : {ps : List Ty} → Args varTypes ps → List Loc → Nat → Nat →
    Stmt
  | _, .nil, _, _, _ => .skip
  | _, .cons (t := t) a as, locs, d, j =>
    .seq (if wp j then atomWord a locs (REXT + j)
      else .seq (atomTo a locs d) (.bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat d))))
      (argsPass wp as locs (d + if wp j then 0 else t.size) (j + 1))

/-- The bytes of the temporaries into which a plain call copies its pointer parameters' arguments,
counting parameters from `j`. -/
def tempBytes (wp : Nat → Bool) : List Ty → Nat → Nat
  | [], _ => 0
  | t :: ts, j => (if wp j then 0 else t.size) + tempBytes wp ts (j + 1)

/-- The bytes that a callee reserves for its parameters, counting from `j`: a word parameter's size,
and the 8 bytes of an address for a pointer parameter. -/
def ptrFrame (wp : Nat → Bool) : List Ty → Nat → Nat
  | [], _ => 0
  | t :: ts, j => (if wp j then t.size else 8) + ptrFrame wp ts (j + 1)

/-- The locations of a plain call's callee's parameters, number `j` first, from offset `o`. Every
parameter is one word in a frame slot, numbered as `SlotsOk` requires so that the last one gets
`FR`. A word parameter keeps its value there, and any other parameter the address of the caller's
copy. -/
def paramLocs (wp : Nat → Bool) : List Ty → Nat → Nat → List Loc
  | [], _, _ => []
  | t :: ts, o, j =>
    let rest := paramLocs wp ts (o + if wp j then t.size else 8) (j + 1)
    (if wp j then .slot o (FR + slotsIn rest) 1 else .aref o (FR + slotsIn rest)) :: rest

@[simp] theorem paramLocs_length (wp : Nat → Bool) :
    ∀ (ps : List Ty) (o j : Nat), (paramLocs wp ps o j).length = ps.length
  | [], _, _ => rfl
  | _ :: ts, _, _ => by simp [paramLocs, paramLocs_length wp ts]

/-- The words of a call's word parameters, last parameter first, with parameter `j`'s word in
scratch slot `REXT + j`. They become the callee's frame slots `FR, FR + 1, …`. -/
def paramWords (wp : Nat → Bool) : List Ty → Nat → List Operand
  | [], _ => []
  | _ :: ts, j => paramWords wp ts (j + 1) ++ (if wp j then [.slot (REXT + j)] else [])

/-- A reference call returns a slot-resident result of one or two words in registers, as a plain
call does and as C returns it. -/
abbrev refWordRet (r : Ty) : Bool := r.slotTy && decide (r.slotN ≤ 2)

/-- A reference call returns any other result with bytes through a result pointer. -/
abbrev resPtr (r : Ty) : Bool := decide (0 < r.size) && !refWordRet r

/-- The words of a reference call's parameters that the convention `cs` passes as two addresses,
counting parameters from `j`, first parameter first: parameter `j`'s word is in scratch slot
`REXT + j` and holds the address of the caller's temporary with the two addresses. -/
def pairWords : List Bool → Nat → List Operand
  | [], _ => []
  | c :: cs, j => (if c then [.slot (REXT + j)] else []) ++ pairWords cs (j + 1)

/-- The scratch slot that holds a plain call's result pointer until the call. -/
abbrev RRES : Nat := RY

/-- The argument words of a plain call, in the order of the C calling convention after the fixed
slots, which are zero: the result pointer when `rp`, then every parameter's word, the first
parameter's first. -/
def callOpsB (rp : Bool) (ps : List Ty) : List Operand :=
  List.replicate FR (.imm 0) ++
    ((if rp then [.slot RRES] else []) ++ paramWords (fun _ => true) ps 0)

/-- Move the `n` frame slots from `k + 1` down by one, the lowest first. -/
def shiftDown (k : Nat) : Nat → Stmt
  | 0 => .skip
  | n + 1 => .seq (.mov k (.slot (k + 1))) (shiftDown (k + 1) n)

/-- The type is a pair of two fields of one shape, so that a reference to it may be two addresses,
one for each field. -/
def _root_.Millipede.Ty.pairTy (t : Ty) : Bool :=
  match t.data.shape with
  | .prod [a, b] => Shape.eqb a b
  | _ => false

/-- The calling convention of a reference call's callee, one flag for each parameter from number
`j`, which says that the parameter is passed as two addresses. A reference parameter of a pair type
whose fields have one shape is two addresses, those of its fields, when `vs` says the body uses it
only through its fields. Every other reference parameter is one address. The flags depend on the
callee alone, so a callee is lowered once whatever places its callers pass. -/
def _root_.Millipede.RArgs.conv {varTypes : List Ty} (vs : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → Nat → List Bool
  | _, _, .nil, _ => []
  | _, _, .own _ as, j => false :: as.conv vs (j + 1)
  | _, _, .shr (t := t) _ as, j => (t.pairTy && vs j) :: as.conv vs (j + 1)
  | _, _, .mut (t := t) _ as, j => (t.pairTy && vs j) :: as.conv vs (j + 1)

/-- The location of a reference parameter whose slot is at `o`: two addresses when `c`, one
otherwise. -/
def refLocC (c : Bool) (o : Nat) : Loc := if c then .ref2 o else .ref o

/-- The size of a reference parameter's slot: two addresses when `c`, one otherwise. -/
def refW (c : Bool) : Nat := if c then 16 else 8

/-- The callee's locations of a reference call's parameters in the convention `cs`, from offset
`o`, counting parameters from `j`. An owned parameter that `wq` marks as a word keeps its value, any
other owned parameter is the address of the caller's copy, and a reference parameter is one or two
addresses. -/
def _root_.Millipede.RArgs.locs {varTypes : List Ty} (wq : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat → List Loc
  | _, _, .nil, _, _, _ => []
  | _, _, .own (t := t) _ as, cs, o, j =>
    (if wq j then .own o else .ref o) :: as.locs wq cs.tail (o + if wq j then t.size else 8) (j + 1)
  | _, _, .shr _ as, cs, o, j =>
    refLocC (cs.headD false) o :: as.locs wq cs.tail (o + refW (cs.headD false)) (j + 1)
  | _, _, .mut _ as, cs, o, j =>
    refLocC (cs.headD false) o :: as.locs wq cs.tail (o + refW (cs.headD false)) (j + 1)

/-- The bytes that a reference callee reserves for its parameters in the convention `cs`, counting
parameters from `j`: a word parameter's size, 8 for one address and 16 for two. -/
def _root_.Millipede.RArgs.frame {varTypes : List Ty} (wq : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat
  | _, _, .nil, _, _ => 0
  | _, _, .own (t := t) _ as, cs, j => (if wq j then t.size else 8) + as.frame wq cs.tail (j + 1)
  | _, _, .shr _ as, cs, j => refW (cs.headD false) + as.frame wq cs.tail (j + 1)
  | _, _, .mut _ as, cs, j => refW (cs.headD false) + as.frame wq cs.tail (j + 1)

/-- The bytes of the temporaries that a reference call writes in its caller's block, counting
parameters from `j`: a copy of each owned argument that `wq` does not mark as a word, and the two
addresses of each reference that the convention `cs` passes as two. -/
def _root_.Millipede.RArgs.temps {varTypes : List Ty} (wq : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → Nat → Nat
  | _, _, .nil, _, _ => 0
  | _, _, .own (t := t) _ as, cs, j => (if wq j then 0 else t.size) + as.temps wq cs.tail (j + 1)
  | _, _, .shr _ as, cs, j => (if cs.headD false then 16 else 0) + as.temps wq cs.tail (j + 1)
  | _, _, .mut _ as, cs, j => (if cs.headD false then 16 else 0) + as.temps wq cs.tail (j + 1)

/-- Pass the reference to place `p` at offset `d` in the convention `c`. When the callee takes two
addresses and `p` is contiguous, the second is that of `p`'s second field, at half its size. -/
def refArg {varTypes : List Ty} {t : Ty} (c : Bool) (p : Place varTypes t) (locs : List Loc) (d : Nat) : Stmt :=
  .seq (placeAddr p locs) (if c && !p.isPair2 then
      .seq (.bin .add RB (.slot RA) (.imm (UInt64.ofNat (t.size / 2)))) (pairStore d)
    else refStore p locs d)

/-- Write a reference call's temporaries in the convention `cs` at offsets from `d`, counting
parameters from `j`: copy each owned argument that `wq` does not mark as a word, and store the two
addresses of each reference that `cs` passes as two. -/
def rargsCopy {varTypes : List Ty} (wq : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → List Loc → Nat → Nat → Stmt
  | _, _, .nil, _, _, _, _ => .skip
  | _, _, .own (t := t) a as, cs, locs, d, j =>
    .seq (if wq j then .skip else atomTo a locs d)
      (rargsCopy wq as cs.tail locs (d + if wq j then 0 else t.size) (j + 1))
  | _, _, .shr p as, cs, locs, d, j =>
    .seq (if cs.headD false then refArg true p locs d else .skip)
      (rargsCopy wq as cs.tail locs (d + if cs.headD false then 16 else 0) (j + 1))
  | _, _, .mut p as, cs, locs, d, j =>
    .seq (if cs.headD false then refArg true p locs d else .skip)
      (rargsCopy wq as cs.tail locs (d + if cs.headD false then 16 else 0) (j + 1))

/-- Put the address of a reference argument's place in scratch slot `x`. -/
def refWord {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) (x : Nat) : Stmt :=
  .seq (placeAddr p locs) (.mov x (.slot RA))

/-- Load the word of each argument of a reference call, parameter `j` into scratch slot `REXT + j`,
with the temporaries from offset `d` as `rargsCopy` writes them: an owned word argument's value, a
temporary's address, or the address of a reference argument's place. -/
def rargsWords {varTypes : List Ty} (wq : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → List Bool → List Loc → Nat → Nat → Stmt
  | _, _, .nil, _, _, _, _ => .skip
  | _, _, .own (t := t) a as, cs, locs, d, j =>
    .seq (if wq j then atomWord a locs (REXT + j)
        else .bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat d)))
      (rargsWords wq as cs.tail locs (d + if wq j then 0 else t.size) (j + 1))
  | _, _, .shr p as, cs, locs, d, j =>
    .seq (if cs.headD false then .bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat d))
        else refWord p locs (REXT + j))
      (rargsWords wq as cs.tail locs (d + if cs.headD false then 16 else 0) (j + 1))
  | _, _, .mut p as, cs, locs, d, j =>
    .seq (if cs.headD false then .bin .add (REXT + j) (.slot BP) (.imm (UInt64.ofNat d))
        else refWord p locs (REXT + j))
      (rargsWords wq as cs.tail locs (d + if cs.headD false then 16 else 0) (j + 1))

/-- Pass a reference call's arguments in the convention `cs`, with its temporaries at offsets from
`d`. The temporaries are written first, because a copy may use the scratch slots from `REXT`, and
then every argument's word is loaded. -/
def rargsPass {varTypes : List Ty} {ps os : List Ty} (wq : Nat → Bool) (args : RArgs varTypes ps os)
    (cs : List Bool) (locs : List Loc) (d : Nat) : Stmt :=
  .seq (rargsCopy wq args cs locs d 0) (rargsWords wq args cs locs d 0)

/-- The location of a word parameter at `l` whose word is in frame slot `k`: a reference keeps its
referent's address there, and any other parameter its value. -/
def Loc.toW : Loc → Nat → Loc
  | .ref o, k => .aref o k
  | l, k => .slot l.off k 1

/-- The locations `ls` of parameters numbered from `j`, with each parameter that `wp` marks moved
to a frame slot, numbered as `SlotsOk` requires so that the last one gets `FR`. -/
def slotW (wp : Nat → Bool) : List Loc → Nat → List Loc
  | [], _ => []
  | l :: ls, j => (if wp j then l.toW (FR + slotsIn (slotW wp ls (j + 1))) else l) :: slotW wp ls (j + 1)

/-- The parameter numbers of the `&mut` arguments, counted from `i`. -/
def _root_.Millipede.RArgs.mutIdx {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat → List Nat
  | _, _, .nil, _ => []
  | _, _, .own _ as, i => as.mutIdx (i + 1)
  | _, _, .shr _ as, i => as.mutIdx (i + 1)
  | _, _, .mut _ as, i => i :: as.mutIdx (i + 1)

/-! ## Tail modes: handing back references in place -/

/-- How a term delivers its value, which is its tail mode:
* `none` writes it at the destination;
* `whole x` says the value is variable `x`'s, in place, so nothing is written;
* `split f0 cs` writes the value's first `f0` bytes, its first component, at the destination, and
  each `(x, off, sz)` in `cs` says that the `sz` bytes at offset `off` of the value are variable
  `x`'s, in place;
* `word k` says the value, of slot-resident type, is in the frame slots from `k`, and nothing is
  written to memory. -/
inductive Tl where
  | none
  | whole (x : Nat)
  | split (f0 : Nat) (cs : List (Nat × Nat × Nat))
  | word (k : Nat)
deriving DecidableEq, Repr

/-- The tail mode under one more binder. -/
def Tl.up : Tl → Tl
  | .none => .none
  | .whole x => .whole (x + 1)
  | .split f0 cs => .split f0 (cs.map fun c => (c.1 + 1, c.2))
  | .word k => .word k

/-- The bytes that a term in tail mode `tm` writes at its destination. -/
def Tl.dsz (t : Ty) : Tl → Nat
  | .none => t.size
  | .whole _ => 0
  | .split f0 _ => f0
  | .word _ => 0

/-- The cost mode of a tail mode: what its tails are charged for copying (`Hb`). A `split` mode
with no in-place component writes the whole value, as `none` does. -/
def Tl.hb : Tl → Hb
  | .whole x => .whole x
  | .split _ [] => .copy
  | .split _ (_ :: _) => .split
  | _ => .copy

@[simp] theorem Tl.hb_none : Tl.none.hb = .copy := rfl
@[simp] theorem Tl.hb_word (k : Nat) : (Tl.word k).hb = .copy := rfl
@[simp] theorem Tl.hb_whole (x : Nat) : (Tl.whole x).hb = .whole x := rfl

theorem Tl.hb_up (tm : Tl) : tm.up.hb = tm.hb.up := by
  cases tm with
  | split f0 cs => cases cs <;> rfl
  | _ => rfl

/-- The operands of the `n` frame slots from `k`, with which a callee returns its result as words.
-/
def retSlots (k n : Nat) : List Operand := (List.range n).map fun j => .slot (k + j)

/-- The in-place components that a tail mode expects of a callee with reference parameters `args`
returning `r`: its `&mut` parameters, at their offsets in the handed-back tuple. -/
def _root_.Millipede.RArgs.comps {varTypes : List Ty} {ps os : List Ty} (r : Ty) (as : RArgs varTypes ps os) :
    List (Nat × Nat × Nat) :=
  (as.mutIdx 0).zip ((tupOffs os (fieldOff (Data.shape (r.carrier × (Ty.tup os).carrier)) 1)).zip
    (os.map Ty.size))

/-- The in-place components of a loop body's handed-back value: the carried variables, shifted by
two for the counter and the accumulator, at their offsets in `pair s (tup ts)`. -/
def _root_.Millipede.Carry.comps {varTypes ts : List Ty} (s : Ty) (cs : Carry varTypes ts) :
    List (Nat × Nat × Nat) :=
  (cs.idxs.map (· + 2)).zip ((tupOffs ts (fieldOff (Data.shape (s.carrier × (Ty.tup ts).carrier)) 1)).zip
    (ts.map Ty.size))

/-- The carried variables after the first occurrence of variable `i`, whose components are handed
back after `i`'s. -/
def _root_.Millipede.Carry.after {varTypes : List Ty} (i : Nat) : {ts : List Ty} → Carry varTypes ts → List Nat
  | _, .nil => []
  | _, .cons m cs => if m.idx = i then cs.idxs else cs.after i

/-- The atoms are the variables `xs`, in order. -/
def _root_.Millipede.Args.areVars {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → List Nat → Bool
  | _, .nil, [] => true
  | _, .cons (.var m) as, x :: xs => m.idx == x && as.areVars xs
  | _, _, _ => false

/-- The sizes of the types. -/
def tySizes (ps : List Ty) : List Nat := ps.map Ty.size

/-- The arguments' words fill the `n` words of the value in order. Each argument, of a type in
`ps` placed at its offset in `oss`, is empty, or slot-resident at a multiple of 8 bytes with its
words from word `lo` on, after the previous argument's or the tag's, and below `n`. -/
def wordsFit : List Ty → List (List Nat) → Nat → Nat → Bool
  | [], [], _, _ => true
  | p :: ps, [o] :: oss, lo, n =>
    if p.size = 0 then wordsFit ps oss lo n
    else p.slotTy && o % 8 == 0 && decide (lo ≤ o / 8) && decide (o / 8 + p.slotN ≤ n) &&
      wordsFit ps oss (o / 8 + p.slotN) n
  | _, _, _, _ => false

/-- A constructor that can be computed into frame slots. The value is slot-resident, the
arguments' words fit in order after the tag word, and a one-byte value is its tag or its one
argument, so that its word is the zero-extended byte. -/
def _root_.Millipede.Ctor.slotOk {ps : List Ty} {t : Ty} (c : Ctor ps t) : Bool :=
  t.slotTy && wordsFit ps c.plan.1 (if c.plan.2.isSome then 1 else 0) t.slotN &&
    (t.size % 8 == 0 || c.plan.2.isSome || tySizes ps == [t.size])

/-- The term can be delivered in tail mode `tm`. In a mode other than `none`, every tail of the
term is `atom (var x)` for `whole x`; a constructor whose first argument is the fresh component and
whose other arguments are the in-place variables at their offsets for `split`; and for `word k` a
slot-resident atom, primitive, contiguous place read, extern call, call, or constructor of
whole-word arguments. The tails are reached through `let`, `if`, `match`, `case`, assignments,
`put`, `take`, borrows and calls. -/
def _root_.Millipede.Exp.Conf : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Tl → Bool
  | _, _, _, .none => true
  | _, _, .atom (.var m), .whole x => m.idx == x
  | _, _, .atom (t := t) _, .word _ => t.slotTy
  | _, _, .prim _ _, .word _ => true
  | _, _, .read (t := t) p, .word _ => p.contig && t.slotTy
  | _, _, .ext _ _, .word _ => true
  | _, _, .callB (r := r) _ _ _, .word _ => r.slotTy
  | _, _, .ok (ε := ε) (α := α) _, .word _ => Ty.slotSum ε α
  | _, _, .err (ε := ε) (α := α) _, .word _ => Ty.slotSum ε α
  | _, _, .mk (ps := ps) c args, .split f0 cs =>
    match ps, args with
    | p0 :: ps', .cons _ rest =>
      decide (c.plan.2 = none) && decide (p0.size = f0) &&
        decide (c.plan.1 = [0] :: cs.map fun c => [c.2.1]) &&
        rest.areVars (cs.map (·.1)) && decide (tySizes ps' = cs.map (·.2.2))
    | _, _ => false
  | _, _, .mk c _, .word _ => c.slotOk
  | _, _, .let_ _ e₂, tm => e₂.Conf tm.up
  | _, _, .ite _ e₁ e₂, tm => e₁.Conf tm && e₂.Conf tm
  | _, _, .match_ _ eE eO, tm => eE.Conf tm.up && eO.Conf tm.up
  | _, _, .assign _ _ k, tm => k.Conf tm
  | _, _, .case _ _ eP eQ, tm => eP.Conf tm.up && eQ.Conf tm.up
  | _, _, .put _ _ _ k, tm => k.Conf tm
  | _, _, .take (dflt := _) _ _ k, tm => k.Conf tm.up
  | _, _, .borrowShr _ _ k, tm => k.Conf tm.up
  | _, _, .borrowMut _ _ k, tm => k.Conf tm.up
  | _, _, .callRefB _ _ _ _ k, tm => k.Conf tm.up
  | _, _, .extMut _ _ k, tm => k.Conf tm.up
  | _, _, .loop _ _ _ _ _ k, tm => k.Conf tm.up
  | _, _, _, _ => false

/-- A term conforms to handing back variable `x` in place exactly when every tail of it is `x`,
which is how the cost semantics decides the reactor step's mode. -/
theorem _root_.Millipede.Exp.conf_whole {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (x : Nat) :
    e.Conf (.whole x) = e.tailVar x := by
  induction e generalizing x with
  | atom a => cases a <;> rfl
  | _ => simp_all [Exp.Conf, Exp.tailVar, Tl.up]

/-! ## Slice views: used only through their elements -/

/-- The atom is variable number `i`. -/
def _root_.Millipede.Atom.isVar {varTypes : List Ty} {t : Ty} (i : Nat) : Atom varTypes t → Bool
  | .var m => m.idx == i
  | .lit _ => false

/-- Some argument atom is variable number `i`. -/
def _root_.Millipede.Args.mentions {varTypes : List Ty} (i : Nat) : {ps : List Ty} → Args varTypes ps → Bool
  | _, .nil => false
  | _, .cons a as => a.isVar i || as.mentions i

/-- Some word argument of an extern call is variable number `i`. -/
def _root_.Millipede.EArgs.mentions {varTypes : List Ty} (i : Nat) : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => false
  | _, .word a as => a.isVar i || as.mentions i
  | _, .bufIn _ as => as.mentions i
  | _, .bufOut as => as.mentions i
  | _, .sliceOut _ _ _ as => as.mentions i
  | _, .wordOut _ _ => true

/-- Some index atom of the place is variable number `i`. -/
def _root_.Millipede.Place.idxMentions {varTypes : List Ty} (i : Nat) : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => false
  | _, .field p _ => p.idxMentions i
  | _, .index (dflt := _) p j => p.idxMentions i || j.isVar i
  | _, .slot (dflt := _) p j => p.idxMentions i || j.isVar i
  | _, .range p lo len => p.idxMentions i || lo.isVar i || len.isVar i
  | _, .pair2 (dflt := _) p j k => p.idxMentions i || j.isVar i || k.isVar i
  | _, .rangeS _ lo len => lo.isVar i || len.isVar i
  | _, .pair2S (dflt := _) _ j k => j.isVar i || k.isVar i

/-- The place is variable number `i` itself. -/
def _root_.Millipede.Place.isVarAt {varTypes : List Ty} (i : Nat) : {t : Ty} → Place varTypes t → Bool
  | _, .var m => m.idx == i
  | _, _ => false

/-- At this place, view variable `i` is used through its elements only: the place is not the view
itself, and no index atom reads it. -/
def _root_.Millipede.Place.VSafe {varTypes : List Ty} {t : Ty} (i : Nat) (p : Place varTypes t) : Bool :=
  !p.idxMentions i && !p.isVarAt i

/-- The arguments of an extern call use view variable `i` through its elements only: no word
argument is the view, and the slices' places and atoms do not read it whole. -/
def _root_.Millipede.EArgs.VSafe {varTypes : List Ty} (i : Nat) : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word a as => !a.isVar i && as.VSafe i
  | _, .bufIn (.const _) as => as.VSafe i
  | _, .bufIn (.slice a lo len) as => a.VSafe i && !lo.isVar i && !len.isVar i && as.VSafe i
  | _, .bufOut as => as.VSafe i
  | _, .sliceOut a lo cap as => a.VSafe i && !lo.isVar i && !cap.isVar i && as.VSafe i
  | _, .wordOut p as => p.VSafe i && as.VSafe i

/-- The type is a view's, a `Slots` shape. Only views are passed on whole. -/
def _root_.Millipede.Ty.isViewTy (t : Ty) : Bool :=
  match t.data.shape with
  | .slots _ _ => true
  | _ => false

/-- The arguments of a reference call use view variable `i` through its elements only, with two
exceptions. A `&` argument may be the view itself when the callee uses that parameter through its
elements only, which `vok j` says of parameter number `j`. A `&mut` argument may be the view
itself when moreover the callee hands it back with its occupancy unchanged, which `mok j` says. -/
def _root_.Millipede.RArgs.VSafe {varTypes : List Ty} (i : Nat) (vok mok : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → Nat → Bool
  | _, _, .nil, _ => true
  | _, _, .own a as, j => !a.isVar i && as.VSafe i vok mok (j + 1)
  | _, _, .shr (t := t) p as, j =>
    (p.VSafe i || p.isVarAt i && t.isViewTy && vok j) && as.VSafe i vok mok (j + 1)
  | _, _, .mut (t := t) p as, j =>
    (p.VSafe i || p.isVarAt i && t.isViewTy && mok j) && as.VSafe i vok mok (j + 1)

/-! ## The hand-back condition of a `&mut` slice borrow

When a `&mut` slice borrow ends, the value semantics writes the handed-back view back into the
array, and element `lo + k` becomes the view's cell `k` only if that cell is full. The machine has
already written the elements in place, so the handed-back view must still have its first `len`
cells full. `Exp.HB` is a syntactic condition under which it does: along every path to a tail, the
view variable is written only through its cells, and the tail constructor carries the hand-back
certificate `Ctor.occs`, with the view variable as its last argument. -/

/-- A write at the place keeps the full cells of view variable `i` full: the place is not rooted at
`i`, or it reaches into `i` through one of its cells first. -/
def _root_.Millipede.Place.keeps {varTypes : List Ty} (i : Nat) : {t : Ty} → Place varTypes t → Bool
  | _, .var m => m.idx != i
  | _, .field p _ => p.keeps i
  | _, .index (dflt := _) p _ => p.keeps i
  | _, .slot (dflt := _) p _ => p.isVarAt i || p.keeps i
  | _, .range p _ _ => p.keeps i
  | _, .pair2 (dflt := _) p _ _ => p.keeps i
  | _, .rangeS _ _ _ => true
  | _, .pair2S (dflt := _) _ _ _ => true

/-- The `&mut` argument places keep the full cells of view variable `i` full. -/
def _root_.Millipede.RArgs.keeps {varTypes : List Ty} (i : Nat) (hb : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → Nat → Bool
  | _, _, .nil, _ => true
  | _, _, .own _ as, j => as.keeps i hb (j + 1)
  | _, _, .shr _ as, j => as.keeps i hb (j + 1)
  | _, _, .mut p as, j => (p.keeps i || p.isVarAt i && hb j) && as.keeps i hb (j + 1)

/-- The `&mut` arguments of a reference call meet the exact hand-back condition for view variable
`i`. None is rooted at `i`, except `i` itself passed on whole to a parameter `j` with `hb j`, and
the first `&mut` argument when it keeps `i`'s cells, as the pair `(s[a], s[b])` or a sub-slice of
`i` does. The first argument is the one written back first, at the call's environment, where its
obligations hold. -/
def _root_.Millipede.RArgs.keepsX {varTypes : List Ty} (i : Nat) (hb : Nat → Bool) :
    {ps os : List Ty} → RArgs varTypes ps os → Nat → Bool → Bool
  | _, _, .nil, _, _ => true
  | _, _, .own _ as, j, s => as.keepsX i hb (j + 1) s
  | _, _, .shr _ as, j, s => as.keepsX i hb (j + 1) s
  | _, _, .mut p as, j, s =>
    (p.root != i || p.isVarAt i && hb j || !s && p.keeps i) && as.keepsX i hb (j + 1) true

/-- No mutable slice of an extern call is rooted at variable `i`. -/
def _root_.Millipede.EArgs.rootsNe {varTypes : List Ty} (i : Nat) : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.rootsNe i
  | _, .bufIn _ as => as.rootsNe i
  | _, .bufOut as => as.rootsNe i
  | _, .sliceOut a _ _ as => a.root != i && as.rootsNe i
  | _, .wordOut p as => p.root != i && as.rootsNe i

/-- The mutable slices of an extern call keep the full cells of view variable `i` full. -/
def _root_.Millipede.EArgs.keeps {varTypes : List Ty} (i : Nat) : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.keeps i
  | _, .bufIn _ as => as.keeps i
  | _, .bufOut as => as.keeps i
  | _, .sliceOut a _ _ as => a.keeps i && as.keeps i
  | _, .wordOut p as => p.keeps i && as.keeps i

/-- The last arguments are the variables `ys`, in order. -/
def _root_.Millipede.Args.endVars {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → List Nat → Bool
  | _, .nil, ys => ys.isEmpty
  | _, .cons (ts := ts) a as, ys =>
    if ts.length + 1 = ys.length then
      match ys with
      | y :: ys' => a.isVar y && as.endVars ys'
      | [] => false
    else as.endVars ys

/-- The exact hand-back condition for view variable `i`, followed by the in-place components `xs`.
It strengthens `Exp.HBv` so that the view's occupancy is handed back unchanged, given the term's
obligations. The view is written only by assignments through its cells, whose obligation is that the
cell is full, or by passing it on whole to a callee that meets the exact condition for that
parameter, and no other `put`, `take`, borrow, reference argument or extern slice is rooted at it.
-/
def _root_.Millipede.Exp.HBx : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat → List Nat → Bool
  | _, _, .let_ _ e₂, i, xs => e₂.HBx (i + 1) (xs.map (· + 1))
  | _, _, .ite _ e₁ e₂, i, xs => e₁.HBx i xs && e₂.HBx i xs
  | _, _, .match_ _ eE eO, i, xs => eE.HBx (i + 1) (xs.map (· + 1)) && eO.HBx (i + 1) (xs.map (· + 1))
  | _, _, .mk c args, i, xs => c.occs.isSome && args.endVars (i :: xs)
  | _, _, .assign p _ k, i, xs => p.keeps i && k.HBx i xs
  | _, _, .case _ _ eP eQ, i, xs => eP.HBx (i + 1) (xs.map (· + 1)) && eQ.HBx (i + 1) (xs.map (· + 1))
  | _, _, .put p _ _ k, i, xs => p.root != i && k.HBx i xs
  | _, _, .take (dflt := _) p _ k, i, xs => p.root != i && k.HBx (i + 1) (xs.map (· + 1))
  | _, _, .borrowShr _ _ k, i, xs => k.HBx (i + 1) (xs.map (· + 1))
  | _, _, .borrowMut p _ k, i, xs => p.keeps i && k.HBx (i + 1) (xs.map (· + 1))
  | _, _, .callRefB _ _ body args k, i, xs =>
    args.keepsX i (fun j => body.HBx j ((args.mutIdx 0).filter (j < ·))) 0 false &&
      k.HBx (i + 1) (xs.map (· + 1))
  | _, _, .extMut _ args k, i, xs => args.rootsNe i && k.HBx (i + 1) (xs.map (· + 1))
  | _, _, .loop _ cs _ _ body k, i, xs =>
    cs.distinct && (!cs.idxs.contains i || body.HBx (i + 2) ((cs.after i).map (· + 2))) &&
      k.HBx (i + 1) (xs.map (· + 1))
  | _, _, _, _, _ => false

/-- The hand-back condition for view variable `i`, followed in the handed-back value by the
in-place components `xs`. Every tail is a certified hand-back constructor whose last arguments are
`i` and then `xs`, and every write on the way keeps `i`'s full cells full. -/
def _root_.Millipede.Exp.HBv : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat → List Nat → Bool
  | _, _, .let_ _ e₂, i, xs => e₂.HBv (i + 1) (xs.map (· + 1))
  | _, _, .ite _ e₁ e₂, i, xs => e₁.HBv i xs && e₂.HBv i xs
  | _, _, .match_ _ eE eO, i, xs => eE.HBv (i + 1) (xs.map (· + 1)) && eO.HBv (i + 1) (xs.map (· + 1))
  | _, _, .mk c args, i, xs => c.occs.isSome && args.endVars (i :: xs)
  | _, _, .assign p _ k, i, xs => p.keeps i && k.HBv i xs
  | _, _, .case _ _ eP eQ, i, xs => eP.HBv (i + 1) (xs.map (· + 1)) && eQ.HBv (i + 1) (xs.map (· + 1))
  | _, _, .put p _ _ k, i, xs => p.keeps i && k.HBv i xs
  | _, _, .take (dflt := _) p _ k, i, xs => p.keeps i && k.HBv (i + 1) (xs.map (· + 1))
  | _, _, .borrowShr _ _ k, i, xs => k.HBv (i + 1) (xs.map (· + 1))
  | _, _, .borrowMut p _ k, i, xs => p.keeps i && k.HBv (i + 1) (xs.map (· + 1))
  | _, _, .callRefB _ _ body args k, i, xs =>
    args.keeps i (fun j => body.HBx j ((args.mutIdx 0).filter (j < ·))) 0 &&
      k.HBv (i + 1) (xs.map (· + 1))
  | _, _, .extMut _ args k, i, xs => args.keeps i && k.HBv (i + 1) (xs.map (· + 1))
  | _, _, .loop _ cs _ _ body k, i, xs =>
    cs.distinct && (!cs.idxs.contains i || body.HBv (i + 2) ((cs.after i).map (· + 2))) &&
      k.HBv (i + 1) (xs.map (· + 1))
  | _, _, _, _, _ => false

/-- The hand-back condition of a `&mut` slice borrow's body, where the view is variable `i` and is
the last handed-back component. -/
abbrev _root_.Millipede.Exp.HB {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (i : Nat) : Bool := e.HBv i []

/-- Slice view `i` is used only through its elements in a term delivered in tail mode `tm`. The
machine holds only a pointer and a length for the view, so the view is never copied whole, though a
tail constructor in a `split` mode may hand it back in place. It is never assigned whole, `put`
into, `take`n from or re-borrowed whole. It may be passed on whole by reference when the callee
uses that parameter through its elements only and, for `&mut`, hands it back with its occupancy
unchanged. -/
def _root_.Millipede.Exp.VSafe : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat → Tl → Bool
  | _, _, .atom a, i, _ => !a.isVar i
  | _, _, .let_ e₁ e₂, i, tm => e₁.VSafe i .none && e₂.VSafe (i + 1) tm.up
  | _, _, .ite c e₁ e₂, i, tm => !c.isVar i && e₁.VSafe i tm && e₂.VSafe i tm
  | _, _, .prim _ args, i, _ => !args.mentions i
  | _, _, .callB _ _ args, i, _ => !args.mentions i
  | _, _, .ok a, i, _ => !a.isVar i
  | _, _, .err a, i, _ => !a.isVar i
  | _, _, .match_ s eE eO, i, tm => !s.isVar i && eE.VSafe (i + 1) tm.up && eO.VSafe (i + 1) tm.up
  | _, _, .ext _ args, i, _ => args.VSafe i
  | _, _, .extMut _ args k, i, tm => args.VSafe i && k.VSafe (i + 1) tm.up
  | _, _, .mk _ args, i, tm =>
    match tm, args with
    | .split _ _, .cons a _ => !a.isVar i
    | _, _ => !args.mentions i
  | _, _, .read p, i, _ => p.VSafe i
  | _, _, .assign p a k, i, tm => p.VSafe i && !a.isVar i && k.VSafe i tm
  | _, _, .case s _ eP eQ, i, tm => !s.isVar i && eP.VSafe (i + 1) tm.up && eQ.VSafe (i + 1) tm.up
  | _, _, .put p j a k, i, tm => p.VSafe i && !j.isVar i && !a.isVar i && k.VSafe i tm
  | _, _, .take (dflt := _) p j k, i, tm => p.VSafe i && !j.isVar i && k.VSafe (i + 1) tm.up
  | _, _, .borrowShr p body k, i, tm => p.VSafe i && body.VSafe (i + 1) .none && k.VSafe (i + 1) tm.up
  | _, _, .borrowMut (t := t) (u := u) p body k, i, tm =>
    p.VSafe i && body.VSafe (i + 1) (.split u.size [(0, fieldOff (Data.shape (u.carrier × t.carrier)) 1, t.size)]) &&
      k.VSafe (i + 1) tm.up
  | _, _, .callRefB (r := r) _ _ body args k, i, tm =>
    args.VSafe i (fun j => body.VSafe j (.split r.size (args.comps r)))
      (fun j => body.VSafe j (.split r.size (args.comps r)) &&
        body.HBx j ((args.mutIdx 0).filter (j < ·))) 0 && k.VSafe (i + 1) tm.up
  | _, _, .guard (.valid p _), i, _ => p.VSafe i
  | _, _, .loop (s := s) _ cs init c body k, i, tm =>
    !init.isVar i && c.VSafe (i + 2) .none && body.VSafe (i + 2) (.split s.size (cs.comps s)) &&
      (!cs.idxs.contains i || body.HBx (i + 2) ((cs.after i).map (· + 2))) && k.VSafe (i + 1) tm.up

/-- The tail mode of a `&mut` borrow's body: the result `u` at the destination, and the reference,
variable `0`, handed back in place. -/
abbrev borrowTl (u t : Ty) : Tl := .split u.size [(0, fieldOff (Data.shape (u.carrier × t.carrier)) 1, t.size)]

/-- The tail mode of a loop body that writes carried variables: the new accumulator at the
destination, and the carried variables handed back in place. -/
abbrev loopTl {varTypes ts : List Ty} (s : Ty) (cs : Carry varTypes ts) : Tl := .split s.size (cs.comps s)

/-- The tail mode of a callee: the result at the destination, and the `&mut` parameters handed
back in place. -/
abbrev callTl {varTypes ps os : List Ty} (r : Ty) (as : RArgs varTypes ps os) : Tl := .split r.size (as.comps r)

/-- The calling convention of a reference call's callee, which passes as two addresses each
reference parameter of a pair type that the body uses only through its fields. -/
abbrev callConv {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (as : RArgs varTypes ps os) : List Bool :=
  as.conv (fun j => body.VSafe j (callTl r as)) 0

theorem _root_.Millipede.RArgs.mutIdx_length {varTypes : List Ty} :
    {ps os : List Ty} → (as : RArgs varTypes ps os) → (i : Nat) → (as.mutIdx i).length = os.length
  | _, _, .nil, _ => rfl
  | _, _, .own _ as, i => as.mutIdx_length (i + 1)
  | _, _, .shr _ as, i => as.mutIdx_length (i + 1)
  | _, _, .mut _ as, i => by simp [RArgs.mutIdx, as.mutIdx_length (i + 1)]

theorem _root_.Millipede.Carry.idxs_length {varTypes : List Ty} :
    {ts : List Ty} → (cs : Carry varTypes ts) → cs.idxs.length = ts.length
  | _, .nil => rfl
  | _, .cons _ cs => by simp [Carry.idxs, cs.idxs_length]

/-- A callee hands back components in place, and is charged as `split`, exactly when it has
`&mut` parameters. -/
theorem callTl_hb {varTypes ps os : List Ty} (r : Ty) (as : RArgs varTypes ps os) :
    (callTl r as).hb = Hb.of !os.isEmpty := by
  have h : (as.comps r).length = os.length := by
    simp [RArgs.comps, as.mutIdx_length, tupOffs_length]
  unfold callTl; cases hc : as.comps r <;> cases os <;> simp_all [Tl.hb, Hb.of]

/-- A loop body in tail mode `split` hands back components in place exactly when the loop carries
variables. -/
theorem loopTl_hb {varTypes ts : List Ty} (s : Ty) (cs : Carry varTypes ts) :
    (loopTl s cs).hb = Hb.of !ts.isEmpty := by
  have h : (cs.comps s).length = ts.length := by
    simp [Carry.comps, cs.idxs_length, tupOffs_length]
  unfold loopTl; cases hc : cs.comps s <;> cases ts <;> simp_all [Tl.hb, Hb.of]

/-! ## Terms -/

/-- Load the one or two scalar arguments of a primitive into `RX` and `RY`. -/
def primLoad {varTypes : List Ty} : {ps : List Ty} → Args varTypes ps → List Loc → Stmt
  | _, .cons a (.cons b _), locs => .seq (atomWord a locs RX) (atomWord b locs RY)
  | _, .cons a .nil, locs => atomWord a locs RX
  | _, .nil, _ => .skip

/-- The code that materialises a scrutinee: nothing for an owned variable, and a copy of its bytes
at `n` for a literal or a reference. -/
def scrutPre {varTypes : List Ty} {t : Ty} : Atom varTypes t → List Loc → Nat → Stmt
  | .var m, locs, n =>
    match locs.getD m.idx default with
    | .own _ | .slot _ _ _ => .skip
    | .ref _ => atomTo (.var m) locs n
    | .ref2 _ | .aref _ _ => atomTo (.var m) locs n
  | .lit v, _, n => writeB (.slot BP) n (Data.encodeBytes v)

/-- Where a scrutinee's bytes are: its variable's offset, or `n` for a literal or a reference. -/
def scrutLoc {varTypes : List Ty} {t : Ty} : Atom varTypes t → List Loc → Nat → Nat
  | .var m, locs, n =>
    match locs.getD m.idx default with
    | .own o | .slot o _ _ => o
    | .ref _ => n
    | .ref2 _ | .aref _ _ => n
  | .lit _, _, n => n

/-- The code that builds a renumbered rest of a `case` at `n'` from the scrutinee at `ls`: the tag
byte, less one when it is above the tested `tag`, and then the `m` payload bytes from `ls + po`,
written at `n' + po'`. -/
def restCode (tag ls po n' po' m : Nat) : Stmt :=
  .seq (.load .w8 RT (.slot BP) (UInt64.ofNat ls))
    (.seq (.bin .ult RX (.imm (UInt64.ofNat tag)) (.slot RT))
    (.seq (.bin .sub RT (.slot RT) (.slot RX))
    (.seq (.store .w8 (.slot BP) (UInt64.ofNat n') (.slot RT))
      (copyM (ls + po) (n' + po') m))))

/-- Compute a guard into the `Result Unit Unit` at `d`, whose tag byte is `1` for ok. -/
def guardCode {varTypes : List Ty} : Guard varTypes → List Loc → Nat → Stmt
  | .valid p _, locs, d => .seq ((placeCheck p locs).getD .skip)
      (.store .w8 (.slot BP) (UInt64.ofNat d) (.slot RY))

/-- The offset of the second field of a pair's shape. -/
abbrev sndOff (u t : Ty) : Nat := fieldOff (Data.shape (u.carrier × t.carrier)) 1

/-! ## Slot-resident variables -/

/-- The frame slot of a place that is a slot-resident variable. -/
def _root_.Millipede.Place.slotOf {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) :
    Option Nat :=
  match p with
  | .var m => (locs.getD m.idx default).slot?
  | _ => none

/-- The place is a whole-word field `x.f` of variable `i`: the field is at a multiple of 8 bytes
and of a slot-resident type of whole words, so a slot-resident `x` reads and writes it as slots. -/
def _root_.Millipede.Place.wordField {varTypes : List Ty} {t : Ty} (i : Nat) : Place varTypes t → Bool
  | .field (.var m) l => m.idx == i && lensOff l % 8 == 0 && t.size % 8 == 0 && t.slotTy
  | _ => false

/-- The slots of a whole-word field of a slot-resident variable: its first slot, and the number of
the variable's slots from there, which keeps the frame bound syntactic. -/
def _root_.Millipede.Place.slotField {varTypes : List Ty} {t : Ty} (p : Place varTypes t) (locs : List Loc) :
    Option (Nat × Nat) :=
  match p with
  | .field (.var m) l =>
    match locs.getD m.idx default with
    | .slot _ k n => if p.wordField m.idx then some (k + lensOff l / 8, n - lensOff l / 8) else none
    | _ => none
  | _ => none

/-- The variable that a tail mode hands back whole, in place, whose memory bytes are then the
value. The in-place components of a `split` may be in memory or in frame slots. -/
def Tl.vars : Tl → List Nat
  | .whole x => [x]
  | _ => []

/-- No slice of an extern call is rooted at variable `i`. -/
def _root_.Millipede.EArgs.noAddr {varTypes : List Ty} (i : Nat) : {ps : List ExtParam} → EArgs varTypes ps → Bool
  | _, .nil => true
  | _, .word _ as => as.noAddr i
  | _, .bufIn (.const _) as => as.noAddr i
  | _, .bufIn (.slice a _ _) as => a.root != i && as.noAddr i
  | _, .bufOut as => as.noAddr i
  | _, .sliceOut a _ _ as => a.root != i && as.noAddr i
  | _, .wordOut p as => p.root != i && as.noAddr i

/-- No reference argument of a call is rooted at variable `i`. -/
def _root_.Millipede.RArgs.noAddr {varTypes : List Ty} (i : Nat) : {ps os : List Ty} → RArgs varTypes ps os → Bool
  | _, _, .nil => true
  | _, _, .own _ as => as.noAddr i
  | _, _, .shr p as => p.root != i && as.noAddr i
  | _, _, .mut p as => p.root != i && as.noAddr i

/-- Variable `i` is never addressed in the term. No place is rooted at it, so it is not read
through a place, borrowed, passed by reference, sliced for an extern, or used by `put`, `take` or
`guard`, though it may be assigned whole and carried through a loop. It is not a scrutinee, except
of a `match` or `case` that is taken apart in its slots. Its uses are then atoms, whole assignments
and in-place hand-backs, which a frame slot serves. The test is syntactic and conservative, and
callee bodies are not examined because they are other activations. -/
def _root_.Millipede.Exp.noAddr : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat → Bool
  | _, _, .atom _, _ => true
  | _, _, .let_ e₁ e₂, i => e₁.noAddr i && e₂.noAddr (i + 1)
  | _, _, .ite _ e₁ e₂, i => e₁.noAddr i && e₂.noAddr i
  | _, _, .prim _ _, _ => true
  | _, _, .callB _ _ _, _ => true
  | _, _, .ok _, _ => true
  | _, _, .err _, _ => true
  | _, _, .match_ (ε := ε) (α := α) s eE eO, i =>
    (!s.isVar i || Ty.slotSum ε α) && eE.noAddr (i + 1) && eO.noAddr (i + 1)
  | _, _, .ext _ args, i => args.noAddr i
  | _, _, .extMut _ args k, i => args.noAddr i && k.noAddr (i + 1)
  | _, _, .mk _ _, _ => true
  | _, _, .read p, i => p.root != i || p.wordField i
  | _, _, .assign p _ k, i => (p.root != i || p.isVarAt i || p.wordField i) && k.noAddr i
  | _, _, .case s sp eP eQ, i => (!s.isVar i || sp.slotOk) && eP.noAddr (i + 1) && eQ.noAddr (i + 1)
  | _, _, .put p _ _ k, i => p.root != i && k.noAddr i
  | _, _, .take (dflt := _) p _ k, i => p.root != i && k.noAddr (i + 1)
  | _, _, .borrowShr p body k, i => p.root != i && body.noAddr (i + 1) && k.noAddr (i + 1)
  | _, _, .borrowMut p body k, i => p.root != i && body.noAddr (i + 1) && k.noAddr (i + 1)
  | _, _, .callRefB _ _ _ args k, i => args.noAddr i && k.noAddr (i + 1)
  | _, _, .guard (.valid p _), i => p.root != i
  | _, _, .loop _ _ _ c body k, i => c.noAddr (i + 2) && body.noAddr (i + 2) && k.noAddr (i + 1)

/-- Parameter `j` of a callee is passed as a word: it is a one-word scalar that the body never
addresses, among the first `FR - REXT` parameters, so its word passes through scratch slot
`REXT + j`. It lives in a frame slot of the callee's frame, and the caller passes its word in the
call's argument list and copies nothing. A parameter the body addresses stays in the callee's
region in memory. -/
def _root_.Millipede.Exp.wordParam {ps : List Ty} {t : Ty} (body : Exp [] ps t) (j : Nat) : Bool :=
  decide (j < FR - REXT) && (ps.getD j .unit).wordTy && body.noAddr j

/-- The number of argument words that the standard calling conventions pass in registers. -/
abbrev ABIW : Nat := 6

/-- The parameters of a reference call that arrive in frame slots: all except those that the
callee's convention passes as two addresses. Each such parameter is one argument word, an owned
word parameter's value or an address, and the callee keeps it in a frame slot. -/
def _root_.Millipede.RArgs.wp {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) (j : Nat) : Bool :=
  !(callConv body args).getD j false

/-- The callee's locations of a reference call's parameters: the parameters that `RArgs.wp` marks
in frame slots, each an owned word parameter's value or an address, and a parameter of two
addresses at its offset in the callee's block. -/
abbrev rlocs {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : List Loc :=
  slotW (args.wp body) (args.locs body.wordParam (callConv body args) 0 0) 0

/-- A whole-word field of variable `i` is read or assigned in the term. -/
def _root_.Millipede.Exp.fieldUse : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat → Bool
  | _, _, .let_ e₁ e₂, i => e₁.fieldUse i || e₂.fieldUse (i + 1)
  | _, _, .ite _ e₁ e₂, i => e₁.fieldUse i || e₂.fieldUse i
  | _, _, .match_ _ eE eO, i => eE.fieldUse (i + 1) || eO.fieldUse (i + 1)
  | _, _, .extMut _ _ k, i => k.fieldUse (i + 1)
  | _, _, .read p, i => p.wordField i
  | _, _, .assign p _ k, i => p.wordField i || k.fieldUse i
  | _, _, .case _ _ eP eQ, i => eP.fieldUse (i + 1) || eQ.fieldUse (i + 1)
  | _, _, .put _ _ _ k, i => k.fieldUse i
  | _, _, .take (dflt := _) _ _ k, i => k.fieldUse (i + 1)
  | _, _, .borrowShr _ body k, i => body.fieldUse (i + 1) || k.fieldUse (i + 1)
  | _, _, .borrowMut _ body k, i => body.fieldUse (i + 1) || k.fieldUse (i + 1)
  | _, _, .callRefB _ _ _ _ k, i => k.fieldUse (i + 1)
  | _, _, .loop _ _ _ c body k, i => c.fieldUse (i + 2) || body.fieldUse (i + 2) || k.fieldUse (i + 1)
  | _, _, _, _ => false

/-- The binder of the scope `e₂` is slot-resident. The binder is that of a `let`, a `match` or
`case` arm, or the continuation of `take` or `extMut`. Its type is slot-resident, `e₂` never
addresses it, and `e₂` uses it as an atom or through a whole-word field. An unused binder stays at
its memory destination, since a slot would cost one more load and more frame slots. -/
def _root_.Millipede.Exp.slotBind {varTypes : List Ty} {s t : Ty} (e₂ : Exp [] (s :: varTypes) t) : Bool :=
  s.slotTy && e₂.noAddr 0 && (!e₂.VSafe 0 .none || e₂.fieldUse 0)

/-- The term makes no whole assignment `i := a` to variable `i` and carries it through no loop.
Together with `Exp.noAddr i`, the term does not write variable `i` at all. -/
def _root_.Millipede.Exp.noAsg : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat → Bool
  | _, _, .let_ e₁ e₂, i => e₁.noAsg i && e₂.noAsg (i + 1)
  | _, _, .ite _ e₁ e₂, i => e₁.noAsg i && e₂.noAsg i
  | _, _, .match_ _ eE eO, i => eE.noAsg (i + 1) && eO.noAsg (i + 1)
  | _, _, .extMut _ _ k, i => k.noAsg (i + 1)
  | _, _, .assign p _ k, i => !p.isVarAt i && !p.wordField i && k.noAsg i
  | _, _, .case _ _ eP eQ, i => eP.noAsg (i + 1) && eQ.noAsg (i + 1)
  | _, _, .put _ _ _ k, i => k.noAsg i
  | _, _, .take (dflt := _) _ _ k, i => k.noAsg (i + 1)
  | _, _, .borrowShr _ body k, i => body.noAsg (i + 1) && k.noAsg (i + 1)
  | _, _, .borrowMut _ body k, i => body.noAsg (i + 1) && k.noAsg (i + 1)
  | _, _, .callRefB _ _ _ _ k, i => k.noAsg (i + 1)
  | _, _, .loop _ cs _ c body k, i =>
    !cs.idxs.contains i && c.noAsg (i + 2) && body.noAsg (i + 2) && k.noAsg (i + 1)
  | _, _, _, _ => true

/-- A loop's counter variable, variable `0` of the condition and the body, is slot-resident:
neither addresses it and the body does not assign it, so its frame slot is the loop's counter
itself and no copy is made per iteration. -/
def _root_.Millipede.Exp.cntSlot {varTypes : List Ty} {s t : Ty} (c : Exp [] (.usize :: s :: varTypes) .bool)
    (body : Exp [] (.usize :: s :: varTypes) t) : Bool :=
  c.noAddr 0 && body.noAddr 0 && body.noAsg 0

/-- A loop's accumulator, variable `1` of the condition and the body and variable `0` of the
continuation, is slot-resident: its type is slot-resident and none of them addresses it. -/
def _root_.Millipede.Exp.accSlot {varTypes : List Ty} {s t u : Ty} (c : Exp [] (.usize :: s :: varTypes) .bool)
    (body : Exp [] (.usize :: s :: varTypes) t) (k : Exp [] (s :: varTypes) u) : Bool :=
  s.slotTy && c.noAddr 1 && body.noAddr 1 && k.noAddr 0

/-- The accumulator's location: the `w` frame slots from `FR + slotsIn locs`, with its reserved
bytes at `n`, or memory at `n`. -/
def accLoc (b : Bool) (locs : List Loc) (n w : Nat) : Loc :=
  if b then .slot n (FR + slotsIn locs) w else .own n

/-- The counter variable's location: frame slot `FR + slotsIn locs`, with its reserved bytes at
`a + 8`, or memory at `a + 8`, in which case the counter itself is the memory cell at `a` and is
copied in each iteration. -/
def cntLoc (b : Bool) (locs : List Loc) (a : Nat) : Loc :=
  if b then .slot (a + 8) (FR + slotsIn locs) 1 else .own (a + 8)

/-- The counter test `RX := counter < N`. -/
def cntTest (lc : Loc) (a N : Nat) : Stmt :=
  match lc with
  | .slot _ k _ => .bin .ult RX (.slot k) (.imm (UInt64.ofNat N))
  | _ => .seq (.load .w64 RX (.slot BP) (UInt64.ofNat a)) (.bin .ult RX (.slot RX) (.imm (UInt64.ofNat N)))

/-- Entering an iteration copies the counter into the counter variable's memory. A slot-resident
counter variable is the counter, so nothing is copied. -/
def cntEnter (lc : Loc) (a : Nat) : Stmt :=
  match lc with
  | .slot _ _ _ => .skip
  | _ => .seq (.load .w64 RT (.slot BP) (UInt64.ofNat a))
      (.store .w64 (.slot BP) (UInt64.ofNat (a + 8)) (.slot RT))

/-- Increment the counter. -/
def cntNext (lc : Loc) (a : Nat) : Stmt :=
  match lc with
  | .slot _ k _ => .bin .add k (.slot k) (.imm 1)
  | _ => .seq (.load .w64 RT (.slot BP) (UInt64.ofNat a))
      (.seq (.bin .add RT (.slot RT) (.imm 1)) (.store .w64 (.slot BP) (UInt64.ofNat a) (.slot RT)))

/-- Zero the counter. -/
def cntInit (lc : Loc) (a : Nat) : Stmt :=
  match lc with
  | .slot _ k _ => .mov k (.imm 0)
  | _ => .store .w64 (.slot BP) (UInt64.ofNat a) (.imm 0)

/-- After the body, move the new accumulator from `lb` to the accumulator. `lb` is the body's
destination `a + 17`, or the frame slots the body computed it into. -/
def accNext (la lb : Loc) (sz : Nat) : Stmt :=
  match la, lb with
  | .slot _ k n, .slot _ k' _ => movSlots k k' n
  | .slot _ k n, l => ldSlots (scalarWidth sz) k (.slot BP) l.off n
  | l, l' => copyM l'.off l.off sz

/-- A loop body that is computed into frame slots. The accumulator is slot-resident, no variable is
carried so the body's value is the new accumulator alone, and every tail of the body computes into
slots. The value goes to the slots after the loop variables' and is moved to the accumulator's, so
there is no store and load per iteration. -/
def _root_.Millipede.Exp.bodyW {varTypes ts : List Ty} {s u : Ty} (c : Exp [] (.usize :: s :: varTypes) .bool)
    (body : Exp [] (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp [] (s :: varTypes) u) : Bool :=
  Exp.accSlot c body k && ts.isEmpty && decide ((Ty.pair s (.tup ts)).size = s.size) &&
    body.Conf (.word FR) &&
    -- no view the body may use is an argument of a constructor into slots
    (List.range varTypes.length).all fun i => !body.VSafe (i + 2) (.split s.size []) || body.VSafe (i + 2) .none

/-- The tail mode of a loop body: into the slots from `T`, or the new accumulator at the
destination with the carried variables in place. -/
def bodyTl {varTypes ts : List Ty} {s u : Ty} (cs : Carry varTypes ts) (c : Exp [] (.usize :: s :: varTypes) .bool)
    (body : Exp [] (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp [] (s :: varTypes) u) (T : Nat) : Tl :=
  if Exp.bodyW c body k then .word T else loopTl s cs

/-- A loop body is charged as `split` exactly when the loop carries variables: a body computed
into slots carries none. -/
theorem bodyTl_hb {varTypes ts : List Ty} {s u : Ty} (cs : Carry varTypes ts) (c : Exp [] (.usize :: s :: varTypes) .bool)
    (body : Exp [] (.usize :: s :: varTypes) (.pair s (.tup ts))) (k : Exp [] (s :: varTypes) u) (T : Nat) :
    (bodyTl cs c body k T).hb = Hb.of !ts.isEmpty := by
  unfold bodyTl
  split
  · rename_i h
    simp only [Exp.bodyW, Bool.and_eq_true] at h
    simpa [Hb.of] using h.1.1.1.2
  · exact loopTl_hb s cs

/-- Where a loop body leaves the new accumulator: the `w` slots from `T`, or its destination
`a + 17`. -/
def bodyLoc (tmb : Tl) (a w : Nat) : Loc :=
  match tmb with
  | .word T => .slot (a + 17) T w
  | _ => .own (a + 17)

/-- The tail mode of a loop condition: into frame slot `T` when its tails compute into slots, and
otherwise its byte at the destination `a + 16`. -/
def flagTl {varTypes : List Ty} (c : Exp [] varTypes .bool) (T : Nat) : Tl :=
  if c.Conf (.word FR) then .word T else .none

theorem flagTl_hb {varTypes : List Ty} (c : Exp [] varTypes .bool) (T : Nat) : (flagTl c T).hb = .copy := by
  unfold flagTl; split <;> rfl

/-- After the condition, load the flag into `RX` from frame slot `T` or from its byte at `a + 16`.
-/
def flagLoad (tmc : Tl) (a : Nat) : Stmt :=
  match tmc with
  | .word k => .mov RX (.slot k)
  | _ => .load .w8 RX (.slot BP) (UInt64.ofNat (a + 16))

/-- The initial accumulator: the atom's bytes at the accumulator's bytes in memory, or its words
in the accumulator's slots. -/
def accInit {varTypes : List Ty} {s : Ty} (la : Loc) (init : Atom varTypes s) (locs : List Loc) : Stmt :=
  match la with
  | .slot _ k n => atomSlots init locs k n
  | l => atomTo init locs l.off

/-- An arm's binder of type `p` at `n'` that takes a payload from memory at `b + o`, where `b` is a
base slot. The payload is loaded into the binder's frame slots from `K` when it is slot-resident,
and copied to its memory otherwise; then `rest` runs with the binder's location. -/
def memArm (sb : Bool) (p : Ty) (K b o n' : Nat) (rest : Loc → Stmt) : Stmt :=
  if sb then .seq (ldSlots (scalarWidth p.size) K (.slot b) o p.slotN) (rest (.slot n' K p.slotN))
  else .seq (copyB (.slot b) o (.slot BP) n' p.size) (rest (.own n'))

/-- The arm of a `case` on a scrutinee in memory at `ls` whose variant is not the tested one. Its
binder of type `q` at `n'` is the rest, which is the other payload at `ls + po` or the whole value
at `ls`, taken as `memArm` takes a payload, so a slot-resident rest is loaded into frame slots. A
renumbered rest is built at `n'` by `restCode`. Then `rest` runs with the binder's location. -/
def restArm (mode : RestMode) (sb : Bool) (q : Ty) (K tag ls po n' : Nat) (rest : Loc → Stmt) :
    Stmt :=
  match mode with
  | .payload => memArm sb q K BP (ls + po) n' rest
  | .whole => memArm sb q K BP (ls + 0) n' rest
  | .retag po' m => .seq (restCode tag ls po n' po' m) (rest (.own n'))

/-- An arm's binder of type `p` at `n'` that takes its value from a slot-resident scrutinee, in the
slots from `src`. The value is a `Result`'s or an enum's payload, or a `case`'s whole rest. It is
moved into the binder's slots from `K`, at most `cnt` of them to keep the frame bound syntactic, or
stored to its memory. -/
def slotArm (sb : Bool) (p : Ty) (K src cnt n' : Nat) (rest : Loc → Stmt) : Stmt :=
  if sb then .seq (movSlots K src (min p.slotN cnt)) (rest (.slot n' K p.slotN))
  else .seq (stSlots (scalarWidth p.size) (.slot BP) n' src (min p.slotN cnt))
    (rest (.own n'))

/-! ## Constructors computed into frame slots -/

/-- Move the words of a constructor's arguments into the `n` slots from `x`. Argument `j`, placed
at byte `o` of the value with `o` a multiple of 8, goes into the slots from `x + o / 8`, at most
up to the destination's last slot. An empty argument, or one whose slots already are those, needs
no code. -/
def argsSlots {varTypes : List Ty} (locs : List Loc) (x n : Nat) : {ps : List Ty} → Args varTypes ps →
    List (List Nat) → Stmt
  | _, .cons (t := p) a as, os :: oss =>
    .seq (if p.slotTy && a.slotOf locs != some (x + os.headD 0 / 8) then
        atomSlots a locs (x + os.headD 0 / 8) (min p.slotN (n - os.headD 0 / 8)) else .skip)
      (argsSlots locs x n as oss)
  | _, _, _ => .skip

/-- A constructor, given its arguments and its plan, into the `n` slots from `x`: the tag byte
zero-extended to a word, then the arguments' words. -/
def ctorSlots {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat)
    (locs : List Loc) (x n : Nat) : Stmt :=
  .seq (match plan.2 with
    | some i => .mov x (.imm (UInt64.ofNat (i % 256)))
    | none => .skip) (argsSlots locs x n args plan.1)

/-- Every argument variable's slots lie wholly outside the `n` slots from `x`, or already are its
words' place there, so computing straight into them overwrites no argument before it is read. The
slot of an argument at `aref` lies outside them. -/
def _root_.Millipede.Args.slotsAway {varTypes : List Ty} (locs : List Loc) (x n : Nat) :
    {ps : List Ty} → Args varTypes ps → List (List Nat) → Bool
  | _, .cons a as, os :: oss =>
    (match a.slotOf locs with
     | some k => k == x + os.headD 0 / 8 || decide (x + n ≤ k) || decide (k + a.slotNw locs ≤ x)
     | none => (a.arefOf locs).all fun k => decide (x + n ≤ k) || decide (k < x)) &&
      as.slotsAway locs x n oss
  | _, _, _ => true

/-- A constructor into the `n` slots from `k`: straight into them, or, when an argument's slots
straddle them, into the scratch slots from `REXT` and then moved. -/
def ctorCode {varTypes ps : List Ty} (args : Args varTypes ps) (plan : List (List Nat) × Option Nat)
    (locs : List Loc) (k n : Nat) : Stmt :=
  if args.slotsAway locs k n plan.1 then ctorSlots args plan locs k n
  else .seq (ctorSlots args plan locs REXT n) (movSlots k REXT n)

/-- A `Result` constructor, `ok` with tag `1` or `err` with tag `0`, with payload atom `a`. In tail
mode `word k` it writes the tag word and the payload's words after it, and otherwise the tag byte
and the payload at the destination. -/
def resultCode {varTypes : List Ty} {p : Ty} (ε α : Ty) (a : Atom varTypes p) (tag : Nat) (tm : Tl)
    (locs : List Loc) (d : Nat) : Stmt :=
  match tm with
  | .word k => if Ty.slotSum ε α then ctorCode (.cons a .nil)
      ([[payloadOff (Data.shape (Except ε.carrier α.carrier))]], some tag) locs k (Ty.result ε α).slotN
    else .skip
  | _ => .seq (.store .w8 (.slot BP) (UInt64.ofNat d) (.imm (UInt64.ofNat tag)))
      (atomTo a locs (d + payloadOff (Data.shape (Except ε.carrier α.carrier))))

/-- The frame slots beyond `FR` that the code of a term needs for its own slot-resident binders.
Callees are not counted, since they run in their own frames. -/
def _root_.Millipede.Exp.slotNeed : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Nat
  | _, _, .atom _ => 0
  | _, _, .let_ (s := s) e₁ e₂ => if e₂.slotBind then max e₁.slotNeed (e₂.slotNeed + s.slotN)
      else max e₁.slotNeed e₂.slotNeed
  | _, _, .ite _ e₁ e₂ => max e₁.slotNeed e₂.slotNeed
  | _, _, .prim _ _ => 0
  | _, _, .callB _ _ _ => 0
  | _, _, .ok _ => 0
  | _, _, .err _ => 0
  | _, _, .match_ (ε := ε) (α := α) _ eE eO =>
    max (if eE.slotBind then eE.slotNeed + ε.slotN else eE.slotNeed)
      (if eO.slotBind then eO.slotNeed + α.slotN else eO.slotNeed)
  | _, _, .ext _ _ => 0
  | _, _, .extMut _ _ k => if k.slotBind then k.slotNeed + 1 else k.slotNeed
  | _, _, .mk _ _ => 0
  | _, _, .read _ => 0
  | _, _, .assign _ _ k => k.slotNeed
  | _, _, .case (p := pt) (q := qt) _ _ eP eQ =>
    max (if eP.slotBind then eP.slotNeed + pt.slotN else eP.slotNeed)
      (if eQ.slotBind then eQ.slotNeed + qt.slotN else eQ.slotNeed)
  | _, _, .put _ _ _ k => k.slotNeed
  | _, _, .take (t := t) (dflt := _) _ _ k => if k.slotBind then k.slotNeed + t.slotN else k.slotNeed
  | _, _, .borrowShr _ body k => max body.slotNeed k.slotNeed
  | _, _, .borrowMut _ body k => max body.slotNeed k.slotNeed
  | _, _, .callRefB _ _ _ _ k => k.slotNeed
  | _, _, .guard _ => 0
  | _, _, .loop (s := s) _ _ _ c body k =>
    let A := if Exp.accSlot c body k then s.slotN else 0
    max (A + (if Exp.cntSlot c body then 1 else 0) +
        max (if c.Conf (.word FR) then max 1 c.slotNeed else c.slotNeed)
          (if Exp.bodyW c body k then max s.slotN body.slotNeed else body.slotNeed))
      (A + k.slotNeed)

/-- A plain call of `body` returns its result as words, at most two of them, when the body can
compute the result into frame slots. Any other result goes through a hidden result pointer. -/
def _root_.Millipede.Exp.wordRet {ps : List Ty} {r : Ty} (body : Exp [] ps r) : Bool :=
  body.Conf (.word FR) && decide (r.slotN ≤ 2)

/-- The frame of a callee as one call site lowers it: where the callee's parameters live, where its
result goes, and how much memory its activation needs. This is data, which the call site computes
once and which every form of the lowering reads. -/
structure CalleeFrame where
  /-- where each parameter lives: in a frame slot from `FR`, or at an offset in the callee's block
  -/
  paramLocs : List Loc
  /-- the bytes reserved at the start of the callee's own block for its parameters, and for the saved
  result pointer of a plain call that passes one; the result follows them -/
  paramBytes : Nat
  /-- the first frame slot after the parameters' slots -/
  firstFree : Nat
  /-- the bytes of the callee's own block: its saved parameter words, its result and its body's own
  data -/
  data : Nat

/-- The callee frame of a plain call of `body`, whose parameters are each one word in a frame slot:
a value or the address of the caller's copy. A callee that returns through the result pointer
saves the pointer in the 8 bytes after its parameters'. -/
abbrev callFrame {ps : List Ty} {r : Ty} (body : Exp [] ps r) : CalleeFrame :=
  { paramLocs := paramLocs body.wordParam ps 0 0
    paramBytes := ptrFrame body.wordParam ps 0 + if body.wordRet then 0 else 8
    firstFree := FR + slotsIn (paramLocs body.wordParam ps 0 0)
    data := (ptrFrame body.wordParam ps 0 + if body.wordRet then 0 else 8) + r.size + body.ownData }

/-- The bytes that a plain call of `body` takes in its caller's block at the watermark: the
temporaries of its pointer parameters, and then the result's when the result goes through the
result pointer. -/
abbrev callerBytes {ps : List Ty} {r : Ty} (body : Exp [] ps r) : Nat :=
  tempBytes body.wordParam ps 0 + if body.wordRet then 0 else r.size

/-- The code of a callee that returns its result through the hidden result pointer, which arrives
in slot `FR` before its `q` parameters' words. It saves the pointer at offset `save` of its region
and moves the parameters' words down to `FR`, runs `body`, which leaves the result at offset `res`,
copies the `size` bytes of the result through the pointer, and leaves the pointer in `RA`. -/
def sretBody (q save res size : Nat) (body : Stmt) : Stmt :=
  .seq (.store .w64 (.slot BP) (UInt64.ofNat save) (.slot FR))
    (.seq (shiftDown FR q)
      (.seq body (.seq (.load .w64 RA (.slot BP) (UInt64.ofNat save))
        (copyB (.slot BP) res (.slot RA) 0 size))))

/-- Copy the two addresses of each parameter at a location `Loc.ref2` in `locs` from the caller's
temporary, whose address arrives in a frame slot from `k`, one slot per such parameter in order,
into the callee's block. -/
def pairsIn : List Loc → Nat → Stmt
  | [], _ => .skip
  | .ref2 o :: ls, k => .seq (copyB (.slot k) 0 (.slot BP) o 16) (pairsIn ls (k + 1))
  | _ :: ls, k => pairsIn ls k

/-- The argument words of a reference call of `body` with arguments `args`, which the callee
receives in its frame slots: zero in the fixed slots, the result pointer when `resPtr` holds, then
the words of the parameters that `RArgs.wp` marks, last parameter first, and then the address of
each temporary of two addresses, first parameter first. -/
def callOpsR {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : List Operand :=
  List.replicate FR (.imm 0) ++ ((if resPtr r then [.slot RRES] else []) ++
    (paramWords (args.wp body) ps 0 ++ pairWords (callConv body args) 0))

/-- The callee frame of a reference call of `body` with arguments `args`, whose parameters are laid
out by the callee's calling convention `callConv`. When the result goes through the result pointer,
the pointer is saved in the 8 bytes after the parameters'. -/
abbrev callRefFrame {varTypes ps os : List Ty} {r : Ty} (body : Exp [] ps (.pair r (.tup os)))
    (args : RArgs varTypes ps os) : CalleeFrame :=
  { paramLocs := rlocs body args
    paramBytes := args.frame body.wordParam (callConv body args) 0 + if resPtr r then 8 else 0
    firstFree := FR + slotsIn (rlocs body args)
    data := (args.frame body.wordParam (callConv body args) 0 + if resPtr r then 8 else 0) +
      r.size + body.ownData }

/-- Where the code of a term is placed in its function's frame. This is data the compiler
computes with, and no proof is involved. -/
structure CodePos where
  /-- how each variable in scope is stored -/
  locations : List Loc
  /-- the watermark: the frame's memory from this offset up is free -/
  frameBytes : Nat
  /-- the offset from the base pointer at which the term's value is written -/
  dest : Nat

/-- The memory lowering of a term in tail mode `tm`: write its value at offset `pos.dest` from the
base pointer, using memory from offset `pos.frameBytes` up, with the variables stored as
`pos.locations` says. -/
def lowerM : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Tl → CodePos → Stmt
  | _, _, .atom (t := t) a, tm, ⟨ρ, _, d⟩ =>
    .seq (.tick (.atom (tm.hb.atomW t)))
      (match tm with
       | .whole _ => .skip
       | .word k => atomSlots a ρ k t.slotN
       | _ => atomTo a ρ d)
  | _, _, .let_ (s := s) e₁ e₂, tm, ⟨ρ, n, d⟩ =>
    if e₂.slotBind then
      -- a slot-resident binder's value goes to its frame slots from `FR + slotsIn ρ`, computed
      -- straight into them when the bound term's tails allow it, and through memory and loads otherwise
      .seq (.tick .let_) (.seq (if e₁.Conf (.word (FR + slotsIn ρ)) then
          lowerM e₁ (.word (FR + slotsIn ρ)) ⟨ρ, n + s.size, n⟩
        else .seq (lowerM e₁ .none ⟨ρ, n + s.size, n⟩)
            (ldSlots (scalarWidth s.size) (FR + slotsIn ρ) (.slot BP) n s.slotN))
        (lowerM e₂ tm.up ⟨.slot n (FR + slotsIn ρ) s.slotN :: ρ, n + s.size, d⟩))
    else
      .seq (.tick .let_) (.seq (lowerM e₁ .none ⟨ρ, n + s.size, n⟩) (lowerM e₂ tm.up ⟨.own n :: ρ, n + s.size, d⟩))
  | _, _, .ite c e₁ e₂, tm, ⟨ρ, n, d⟩ =>
    .seq (.tick .ite) (.seq (atomWord c ρ RT)
      (.ite (.slot RT) (lowerM e₁ tm ⟨ρ, n, d⟩) (lowerM e₂ tm ⟨ρ, n, d⟩)))
  | _, _, .prim (r := r) p args, tm, ⟨ρ, _, d⟩ =>
    let pc := primCode p [.slot RX, .slot RY]
    .seq (.tick pc.1) (.seq (primLoad args ρ)
      (match tm with
       | .word k => .bin pc.2.1 k pc.2.2.1 pc.2.2.2
       | _ => .seq (.bin pc.2.1 RT pc.2.2.1 pc.2.2.2)
          (.store (scalarWidth r.size) (.slot BP) (UInt64.ofNat d) (.slot RT))))
  | _, _, .callB (ps := ps) (r := r) name body args, tm, ⟨ρ, n, d⟩ =>
    -- every parameter is a word in the callee's frame slots: a word parameter's value, or the
    -- address of a temporary at the watermark into which the argument is copied; the callee's
    -- own block holds its saved parameter words and its result
    let callee : CalleeFrame := callFrame body
    .seq (.tick (.call (ctxWords ps + width r)))
      (.seq (argsPass body.wordParam args ρ n 0)
      (if body.wordRet then
        -- a result of at most two words is returned as words: the callee computes it into its
        -- slots from `callee.firstFree`, and the return writes them to the destination slots, or
        -- to the scratch slots from `REXT` before they are stored
        .seq (.call name (callee.firstFree + max r.slotN body.slotNeed) callee.data
            (.seq (.block BP) (lowerM body (.word callee.firstFree) ⟨callee.paramLocs, callee.paramBytes + r.size, callee.paramBytes⟩)) (retSlots callee.firstFree r.slotN)
            (callOpsB false ps) (match tm with | .word k => k | _ => REXT) callee.data)
          (match tm with
           | .word _ => .skip
           | _ => stSlots (scalarWidth r.size) (.slot BP) d REXT r.slotN)
      else
        -- any other result goes through the result pointer: the destination, or in tail mode
        -- `word` a temporary above the parameters' temporaries, from which it is loaded
        .seq (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat
            (match tm with | .word _ => n + tempBytes body.wordParam ps 0 | _ => d))))
          (.seq (.call name (callee.firstFree + max 1 body.slotNeed) callee.data
            (.seq (.block BP) (sretBody ps.length (callee.paramBytes - 8) callee.paramBytes r.size
              (lowerM body .none ⟨callee.paramLocs, callee.paramBytes + r.size, callee.paramBytes⟩)))
            [.slot RA] (callOpsB true ps) REXT callee.data)
          (match tm with
           | .word k => ldSlots (scalarWidth r.size) k (.slot BP) (n + tempBytes body.wordParam ps 0) r.slotN
           | _ => .skip))))
  | _, _, .ok (ε := ε) (α := α) a, tm, ⟨ρ, _, d⟩ =>
    .seq (.tick (.ctor (width (.result ε α)))) (resultCode ε α a 1 tm ρ d)
  | _, _, .err (ε := ε) (α := α) a, tm, ⟨ρ, _, d⟩ =>
    .seq (.tick (.ctor (width (.result ε α)))) (resultCode ε α a 0 tm ρ d)
  | _, _, .match_ (ε := ε) (α := α) (t := t) s eE eO, tm, ⟨ρ, n, d⟩ =>
    -- the scrutinee is at `ls`, after a literal or a reference is copied to `n`; the payload is copied
    -- to the arm's variable at `n'` or loaded into its frame slots
    let S := (Ty.result ε α).size
    let po := payloadOff (Data.shape (Except ε.carrier α.carrier))
    let ls := scrutLoc s ρ n
    let n' := n + S
    match s.slotOf ρ with
    | some k =>
      -- a slot-resident scrutinee: the tag is the low byte of its first word, the payload the words
      -- after it
      .seq (.tick (.match_ (width (.result ε α)))) (.seq (.bin .band RT (.slot k) (.imm 0xFF))
        (.ite (.slot RT)
          (slotArm eO.slotBind α (FR + slotsIn ρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerM eO tm.up ⟨l :: ρ, n' + α.size, d⟩)
          (slotArm eE.slotBind ε (FR + slotsIn ρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerM eE tm.up ⟨l :: ρ, n' + ε.size, d⟩)))
    | none =>
    .seq (.tick (.match_ (width (.result ε α)))) (.seq (scrutPre s ρ n) (.seq (.load .w8 RT (.slot BP) (UInt64.ofNat ls))
      (.ite (.slot RT)
        (memArm eO.slotBind α (FR + slotsIn ρ) BP (ls + po) n'
          fun l => lowerM eO tm.up ⟨l :: ρ, n' + α.size, d⟩)
        (memArm eE.slotBind ε (FR + slotsIn ρ) BP (ls + po) n'
          fun l => lowerM eE tm.up ⟨l :: ρ, n' + ε.size, d⟩))))
  | _, _, .ext sig args, tm, ⟨ρ, _, d⟩ =>
    let out := extArgs args ρ REXT
    .seq (.tick (.ext args.depth args.slices)) (.seq out.code
      (match tm with
       | .word k => .seq (.ext sig.sym sig.noreturn k out.record sig.flatC) .skip
       | _ => .seq (.ext sig.sym sig.noreturn RX out.record sig.flatC) (.store .w64 (.slot BP) (UInt64.ofNat d) (.slot RX))))
  | _, _, .extMut sig args k, tm, ⟨ρ, n, d⟩ =>
    -- the result word goes to `n`, the continuation's variable, or to its frame slot; the slice is
    -- written in place
    let out := extArgs args ρ REXT
    .seq (.tick (.ext args.depth args.slices)) (.seq out.code
      (if k.slotBind then
        .seq (.ext sig.sym sig.noreturn (FR + slotsIn ρ) out.record sig.flatC)
          (lowerM k tm.up ⟨.slot n (FR + slotsIn ρ) 1 :: ρ, n + 8, d⟩)
      else .seq (.ext sig.sym sig.noreturn RX out.record sig.flatC)
        (.seq (.store .w64 (.slot BP) (UInt64.ofNat n) (.slot RX))
          (lowerM k tm.up ⟨.own n :: ρ, n + 8, d⟩))))
  | _, _, .mk (ps := ps) (t := t) c args, tm, ⟨ρ, _, d⟩ =>
    match tm, mkCode? c args ρ d (tm.hb.mkW ps t) with
    | .none, some code => code
    | _, _ =>
    .seq (.tick (.ctor (tm.hb.mkW ps t)))
      (match tm with
       | .word k => if c.slotOk then ctorCode args c.plan ρ k t.slotN else .skip
       | _ => .seq (argsTo args
          (match tm with
           | .split _ _ => c.plan.1.take 1
           | _ => c.plan.1) ρ d)
        (match c.plan.2 with
         | some i => .store .w8 (.slot BP) (UInt64.ofNat d) (.imm (UInt64.ofNat i))
         | none => .skip))
  | _, _, .read (t := t) p, tm, ⟨ρ, _, d⟩ =>
    .seq (.tick (.mem p.depth (width t)))
      (match p.slotField ρ with
       | some (K, nw) =>
         -- a whole-word field of a slot-resident variable: its slots
         match tm with
         | .word k => movSlots k K (min t.slotN nw)
         | _ => stSlots (scalarWidth t.size) (.slot BP) d K (min t.slotN nw)
       | none =>
         match tm with
         | .word k => .seq (placeAddrD p ρ).1
           (ldSlots (scalarWidth t.size) k (.slot RA) (placeAddrD p ρ).2 t.slotN)
         | _ => placeRead p ρ d)
  | _, _, .assign (t := t) p a k, tm, ⟨ρ, n, d⟩ =>
    match p.slotOf ρ with
    | some x => .seq (.tick (.mem p.depth (width t)))
      (.seq (atomSlots a ρ x (ρ.getD p.root default).nw) (lowerM k tm ⟨ρ, n, d⟩))
    | none =>
      match p.slotField ρ with
      | some (K, nw) =>
        -- a whole-word field of a slot-resident variable: the atom's words into its slots
        .seq (.tick (.mem p.depth (width t))) (.seq (atomSlotsS a ρ K (min t.slotN nw))
          (lowerM k tm ⟨ρ, n, d⟩))
      | none =>
        .seq (.tick (.mem p.depth (width t))) (.seq (assignW p a ρ n) (lowerM k tm ⟨ρ, n, d⟩))
  | _, _, .case (t := t) (p := pt) (q := qt) (u := u) s sp eP eQ, tm, ⟨ρ, n, d⟩ =>
    let po := payloadOff t.data.shape
    let ls := scrutLoc s ρ n
    let n' := n + t.size
    match s.slotOf ρ with
    | some k =>
      -- a slot-resident scrutinee: the tag is the low byte of its first word, the payload the words
      -- after it, and the rest either those words or the whole value's
      .seq (.tick (.match_ (width t))) (.seq (.bin .band RT (.slot k) (.imm 0xFF))
        (.seq (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag)))
        (.ite (.slot RX)
          (slotArm eP.slotBind pt (FR + slotsIn ρ) (k + 1) (s.slotNw ρ - 1) n'
            fun l => lowerM eP tm.up ⟨l :: ρ, n' + pt.size, d⟩)
          (slotArm eQ.slotBind qt (FR + slotsIn ρ) (k + sp.restOff) (s.slotNw ρ - sp.restOff) n'
            fun l => lowerM eQ tm.up ⟨l :: ρ, n' + qt.size, d⟩))))
    | none =>
    .seq (.tick (.match_ (width t))) (.seq (scrutPre s ρ n) (.seq (.load .w8 RT (.slot BP) (UInt64.ofNat ls))
      (.seq (.bin .eq RX (.slot RT) (.imm (UInt64.ofNat sp.tag)))
      (.ite (.slot RX)
        (memArm eP.slotBind pt (FR + slotsIn ρ) BP (ls + po) n'
          fun l => lowerM eP tm.up ⟨l :: ρ, n' + pt.size, d⟩)
        (restArm sp.mode eQ.slotBind qt (FR + slotsIn ρ) sp.tag ls po n'
          fun l => lowerM eQ tm.up ⟨l :: ρ, n' + qt.size, d⟩)))))
  | _, _, .put (t := t) p i a k, tm, ⟨ρ, n, d⟩ =>
    .seq (.tick (.mem (p.depth + 1) (width t))) (.seq (atomTo a ρ n)
      (.seq (placeAddr p ρ) (.seq (elemAddr i ρ t.size)
        (.seq (copyB (.slot BP) n (.slot RA) 0 t.size) (lowerM k tm ⟨ρ, n, d⟩)))))
  | _, _, .take (t := t) (dflt := _) p i k, tm, ⟨ρ, n, d⟩ =>
    .seq (.tick (.mem (p.depth + 1) (width t)))
      (.seq (placeAddr p ρ) (.seq (elemAddr i ρ t.size)
        (memArm k.slotBind t (FR + slotsIn ρ) RA 0 n fun l => lowerM k tm.up ⟨l :: ρ, n + t.size, d⟩)))
  | _, _, .borrowShr (u := u) p body k, tm, ⟨ρ, n, d⟩ =>
    .seq (.tick (.ref p.depth)) (.seq (borrowSet p ρ n)
      (.seq (lowerM body .none ⟨p.bindLoc ρ n :: ρ, n + p.slotW + u.size, n + p.slotW⟩)
        (lowerM k tm.up ⟨.own (n + p.slotW) :: ρ, n + p.slotW + u.size, d⟩)))
  | _, _, .borrowMut (t := t) (u := u) p body k, tm, ⟨ρ, n, d⟩ =>
    .seq (.tick (.ref p.depth)) (.seq (borrowSet p ρ n)
      (.seq (lowerM body (borrowTl u t) ⟨p.bindLoc ρ n :: ρ, n + p.slotW + u.size, n + p.slotW⟩)
        (lowerM k tm.up ⟨.own (n + p.slotW) :: ρ, n + p.slotW + u.size, d⟩)))
  | _, _, .callRefB (ps := ps) (r := r) name _ body args k, tm, ⟨ρ, n, d⟩ =>
    -- every parameter is one word in the callee's frame slots: an owned word argument's value, the
    -- address of a copy at the watermark, the address of a reference argument's place, or the
    -- address of a temporary holding a pair's two addresses, which the callee copies into its own
    -- block; a result of one or two words comes back in registers and any other result with bytes
    -- goes through the result pointer, into the continuation's variable
    let callee : CalleeFrame := callRefFrame body args
    let temps := args.temps body.wordParam (callConv body args) 0
    let ops := callOpsR body args
    let q := (paramWords (args.wp body) ps 0).length
    let code := .seq (pairsIn callee.paramLocs (FR + q))
      (lowerM body (callTl r args) ⟨callee.paramLocs, callee.paramBytes + r.size, callee.paramBytes⟩)
    .seq (.tick (.callR args.depth args.refs args.ownWords))
      (.seq (rargsPass body.wordParam args (callConv body args) ρ n)
      (if resPtr r then
        .seq (.bin .add RRES (.slot BP) (.imm (UInt64.ofNat (n + temps))))
          (.seq (.call name (max ops.length (callee.firstFree + body.slotNeed)) callee.data
              (.seq (.block BP) (sretBody (ops.length - FR - 1) (callee.paramBytes - 8)
                callee.paramBytes r.size code))
              [.slot RA] ops REXT callee.data)
            (lowerM k tm.up ⟨.own (n + temps) :: ρ, n + temps + r.size, d⟩))
      else if refWordRet r then
        -- a result of one or two words: the callee loads it from its block into the scratch slots
        -- from `RX` and returns them, and the caller stores them at its watermark
        .seq (.call name (max ops.length (callee.firstFree + body.slotNeed)) callee.data
            (.seq (.block BP) (.seq code
              (ldSlots (scalarWidth r.size) RX (.slot BP) callee.paramBytes r.slotN)))
            (retSlots RX r.slotN) ops REXT callee.data)
          (.seq (stSlots (scalarWidth r.size) (.slot BP) (n + temps) REXT r.slotN)
            (lowerM k tm.up ⟨.own (n + temps) :: ρ, n + temps + r.size, d⟩))
      else
        .seq (.call name (max ops.length (callee.firstFree + body.slotNeed)) callee.data
            (.seq (.block BP) code) [] ops 0 callee.data)
          (lowerM k tm.up ⟨.own (n + temps) :: ρ, n + temps, d⟩)))
  | _, _, .guard g, _, ⟨ρ, _, d⟩ => .seq (.tick (.mem g.depth 0)) (guardCode g ρ d)
  | _, _, .loop (s := s) N cs init c body k, tm, ⟨ρ, n, d⟩ =>
    -- The accumulator is at `n`, which is the continuation's variable, so nothing is copied at the
    -- exit, or in frame slots. Above it are the loop's cells: the counter at `a` or in the counter
    -- variable's frame slot, the counter variable at `a + 8`, the condition at `a + 16` or in frame
    -- slot `T` after the loop variables', and the body's new accumulator at `a + 17` or in the slots
    -- from `T`. The body writes the carried variables and hands them back in place, so nothing is
    -- copied for them.
    let a := n + s.size
    let m := a + 17 + s.size
    let la := accLoc (Exp.accSlot c body k) ρ n s.slotN
    let lc := cntLoc (Exp.cntSlot c body) (la :: ρ) a
    let ρ' := lc :: la :: ρ
    let tmc := flagTl c (FR + slotsIn ρ')
    let tmb := bodyTl cs c body k (FR + slotsIn ρ')
    .seq (.tick (.loop (width s))) (.seq (accInit la init ρ)
      (.seq (cntInit lc a)
      (.seq (.while
        (.seq (cntTest lc a N)
            (.ite (.slot RX)
              (.seq (cntEnter lc a)
                (.seq (lowerM c tmc ⟨ρ', m, a + 16⟩)
                  (.seq (flagLoad tmc a)
                    (.ite (.slot RX) .skip (.tick (.iter (width s)))))))
              .skip))
        (.slot RX)
        (.seq (.tick (.iter (width s))) (.seq (lowerM body tmb ⟨ρ', m, a + 17⟩)
          (.seq (accNext la (bodyLoc tmb a s.slotN) s.size) (cntNext lc a)))))
        (lowerM k tm.up ⟨la :: ρ, a, d⟩))))

/-- The place has no `Slots` cell selector. -/
def _root_.Millipede.Place.noSlot {varTypes : List Ty} : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => true
  | _, .field p _ => p.noSlot
  | _, .index (dflt := _) p _ => p.noSlot
  | _, .slot (dflt := _) _ _ => false
  | _, .range p _ _ => p.noSlot
  | _, .pair2 (dflt := _) p _ _ => p.noSlot
  | _, .rangeS _ _ _ => false
  | _, .pair2S (dflt := _) _ _ _ => false

/-- The window of a place's occupancies within its root's. For a variable followed by certified
field lenses only, the place's components are the root's at `[o, o + n)`. The result is `none`
past an element or cell selector, or an uncertified lens. -/
def _root_.Millipede.Place.occWin {varTypes : List Ty} : {t : Ty} → Place varTypes t → Option (Nat × Nat)
  | _, .var (t := t) _ => some (0, Data.occsN t.carrier)
  | _, .field (s := s) (t := t) p l => match p.occWin with
    | some (o, _) => if l.law.isSome then some (o + Data.occsOff s.carrier l.index, Data.occsN t.carrier)
      else none
    | none => none
  | _, _ => none

/-- The window of the root's occupancies that a write to the place may change. It is the window of
the place's longest prefix of certified fields, or an empty window when that prefix is followed by
a `Slots` cell, because a write through a full cell keeps every cell's occupancy. -/
def _root_.Millipede.Place.setWin {varTypes : List Ty} : {t : Ty} → Place varTypes t → Nat × Nat
  | _, .var (t := t) _ => (0, Data.occsN t.carrier)
  | _, .field p l => ((Place.field p l).occWin).getD p.setWin
  | _, .index (dflt := _) p _ => p.setWin
  | _, .slot (dflt := _) p _ => match p.occWin with
    | some (o, _) => (o, 0)
    | none => p.setWin
  | _, .range p _ _ => p.setWin
  | _, .pair2 (dflt := _) p _ _ => p.setWin
  | _, .rangeS (t := t) (n := n) _ _ _ => (0, Data.occsN (Ty.slots t n).carrier)
  | _, .pair2S (t := t) (n := n) (dflt := _) _ _ _ => (0, Data.occsN (Ty.slots t n).carrier)

/-- Every `Slots` cell selector of the place is on a place whose occupancy window within its root's
is apart from `w`. -/
def _root_.Millipede.Place.slotsAway {varTypes : List Ty} (w : Nat × Nat) : {t : Ty} → Place varTypes t → Bool
  | _, .var _ => true
  | _, .field p _ => p.slotsAway w
  | _, .index (dflt := _) p _ => p.slotsAway w
  | _, .slot (dflt := _) p _ => p.slotsAway w && match p.occWin with
    | some (o, n) => decide (w.1 + w.2 ≤ o ∨ o + n ≤ w.1)
    | none => false
  | _, .range p _ _ => p.slotsAway w
  | _, .pair2 (dflt := _) p _ _ => p.slotsAway w
  | _, .rangeS _ _ _ => false
  | _, .pair2S (dflt := _) _ _ _ => false

/-- The `&mut` arguments of a reference call that go through `Slots` cells stay valid across the
earlier write-backs, where `prev` holds the roots and write windows of the earlier `&mut`
arguments. The value semantics writes the arguments back one after another, so the obligation of a
later place through a `Slots` cell, that the cell is full, is about the value after the earlier
write-backs, which the bytes cannot show because cells have no tags. The condition is decided on
occupancies instead. A later argument on the root of an earlier one may go through a cell when the
cell's `Slots` is reached from the root by certified fields only and its occupancies are apart from
the earlier argument's write window, as for `&mut pool.count` followed by `&mut pool.slots[k]`. -/
def _root_.Millipede.RArgs.mutOk {varTypes : List Ty} (prev : List (Nat × (Nat × Nat))) :
    {ps os : List Ty} → RArgs varTypes ps os → Bool
  | _, _, .nil => true
  | _, _, .own _ as => as.mutOk prev
  | _, _, .shr _ as => as.mutOk prev
  | _, _, .mut p as => prev.all (fun e => e.1 != p.root || p.slotsAway e.2) &&
    as.mutOk ((p.root, p.setWin) :: prev)

/-- The places of a reference call's arguments can be lowered: each is contiguous, or a slice of a
contiguous place. -/
def _root_.Millipede.RArgs.memOk {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Bool
  | _, _, .nil => true
  | _, _, .own _ as => as.memOk
  | _, _, .shr p as => p.refOk && as.memOk
  | _, _, .mut p as => p.refOk && as.memOk

/-- The slice arguments of a reference call, as the callee's parameter number, counted from `j`,
and whether the slice is passed `&mut`. -/
def _root_.Millipede.RArgs.views {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Nat →
    List (Nat × Bool)
  | _, _, .nil, _ => []
  | _, _, .own _ as, j => as.views (j + 1)
  | _, _, .shr p as, j => (if p.isRange then [(j, false)] else []) ++ as.views (j + 1)
  | _, _, .mut p as, j => (if p.isRange then [(j, true)] else []) ++ as.views (j + 1)

/-- Each argument that is the pair `p[i], p[j]` has a parameter that the convention `cs` passes as
two addresses. -/
def _root_.Millipede.RArgs.pairConv {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → List Bool → Bool
  | _, _, .nil, _ => true
  | _, _, .own _ as, cs => as.pairConv cs.tail
  | _, _, .shr p as, cs => (!p.isPair2 || cs.headD false) && as.pairConv cs.tail
  | _, _, .mut p as, cs => (!p.isPair2 || cs.headD false) && as.pairConv cs.tail

/-- The callee's slice parameters are views, as in a slice borrow's body. Each is used only through
its elements, and a `&mut` one meets the hand-back condition, followed by the later `&mut`
parameters. A parameter for the pair `p[i], p[j]` is two addresses in the callee's convention. -/
def _root_.Millipede.RArgs.viewsOk {varTypes ps os : List Ty} {r : Ty} (args : RArgs varTypes ps os)
    (body : Exp [] ps (.pair r (.tup os))) : Bool :=
  (args.views 0).all (fun (j, m) => body.VSafe j (callTl r args) &&
    (!m || body.HBv j ((args.mutIdx 0).filter (j < ·)))) &&
  args.pairConv (callConv body args)

/-- The term is in the fragment that the memory lowering handles, callees included. The module doc
lists what is refused. -/
def _root_.Millipede.Exp.memOk : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Bool
  | _, _, .atom _ => true
  | _, _, .let_ e₁ e₂ => e₁.memOk && e₂.memOk
  | _, _, .ite _ e₁ e₂ => e₁.memOk && e₂.memOk
  | _, _, .prim _ _ => true
  | _, _, .callB (ps := ps) _ body _ =>
    body.memOk && decide (ps.length + (if body.wordRet then 0 else 1) ≤ ABIW)
  | _, _, .ok _ => true
  | _, _, .err _ => true
  | _, _, .match_ _ eE eO => eE.memOk && eO.memOk
  | _, _, .ext _ args =>
    args.noOut && args.memOk && decide (args.wordCount ≤ FR - REXT)
  | _, _, .extMut sig args k =>
    sig.mutOk args && args.memOk && decide (args.wordCount ≤ FR - REXT) && k.memOk
  | _, _, .mk _ _ => true
  | _, _, .read p => p.memOk
  | _, _, .assign p _ k => p.memOk && k.memOk
  | _, _, .case (t := t) _ _ eP eQ =>
    (match t.data.shape with
     | .sum vs => decide (vs.length ≤ 2 ^ 8)
     | _ => false) && eP.memOk && eQ.memOk
  | _, _, .put p _ _ k => p.contig && k.memOk
  | _, _, .take (dflt := _) p _ k => p.contig && k.memOk
  | _, _, .borrowShr p body k =>
    p.refOk && (p.contig || body.VSafe 0 .none) && body.memOk && k.memOk
  | _, _, .borrowMut (t := t) (u := u) p body k =>
    p.refOk && (p.contig || body.VSafe 0 (borrowTl u t) && (!p.isRange || body.HB 0)) &&
      body.Conf (borrowTl u t) &&
      body.memOk && k.memOk
  | _, _, .callRefB (ps := ps) (r := r) _ _ body args k =>
    args.memOk && args.mutOk [] && args.viewsOk body && body.Conf (callTl r args) && body.memOk &&
      decide (ps.length + (if resPtr r then 1 else 0) ≤ ABIW) && k.memOk
  | _, _, .guard (.valid p _) => (placeCheck p []).isSome
  | _, _, .loop (s := s) N cs _ c body k =>
    decide (N < UInt64.size) && cs.distinct && body.Conf (loopTl s cs) && c.memOk && body.memOk &&
      k.memOk

/-! ## Refusal messages

`Exp.memWhy` names the first construct of a term that `Exp.memOk` refuses. It is used only for
`lower`'s error message, and no theorem depends on it. -/

/-- The first refused argument place of a reference call. -/
def _root_.Millipede.RArgs.memWhy {varTypes : List Ty} : {ps os : List Ty} → RArgs varTypes ps os → Option String
  | _, _, .nil => none
  | _, _, .own _ as => as.memWhy
  | _, _, .shr p as | _, _, .mut p as =>
    if p.refOk then as.memWhy
    else some "a reference argument that is a non-contiguous place (a selector under a slice or a \
        pair `p[i], p[j]`, or a slice or pair of one)"

/-- The first construct of a term that the pipeline refuses, or `none`. -/
def _root_.Millipede.Exp.memWhy : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → Option String
  | _, _, .atom _ => none
  | _, _, .let_ e₁ e₂ => e₁.memWhy <|> e₂.memWhy
  | _, _, .ite _ e₁ e₂ => e₁.memWhy <|> e₂.memWhy
  | _, _, .prim _ _ => none
  | _, _, .callB (ps := ps) _ body _ =>
    if ps.length + (if body.wordRet then 0 else 1) ≤ ABIW then body.memWhy
    else some "a call that passes more than six words: its parameters and a result pointer"
  | _, _, .ok _ => none
  | _, _, .err _ => none
  | _, _, .match_ _ eE eO => eE.memWhy <|> eO.memWhy
  | _, _, .ext _ args =>
    if !args.noOut then some "a plain extern call with a mutable slice (use the extMut form)"
    else if !args.memOk then some "an extern buffer that is a slice of a non-contiguous place"
    else if !decide (args.wordCount ≤ FR - REXT) then
      some "an extern call with more argument words than the scratch frame holds (FR - REXT)"
    else none
  | _, _, .extMut sig args k =>
    if !sig.mutOk args then
      some "an extern call writing memory whose outputs are not exactly one mutable slice, or one U64 place for a C function's second result word"
    else if !args.memOk then some "an extern buffer that is a slice of a non-contiguous place"
    else if !decide (args.wordCount ≤ FR - REXT) then
      some "an extern call with more argument words than the scratch frame holds (FR - REXT)"
    else k.memWhy
  | _, _, .mk _ _ => none
  | _, _, .read p =>
    if p.memOk then none else some "a read of a non-contiguous place (a selector under a slice or a pair)"
  | _, _, .assign p _ k =>
    if p.memOk then k.memWhy
    else some "an assignment to a non-contiguous place (a selector under a slice or a pair)"
  | _, _, .case (t := t) _ _ eP eQ =>
    if (match t.data.shape with
     | .sum vs => decide (vs.length ≤ 2 ^ 8)
     | _ => false) then eP.memWhy <|> eQ.memWhy
    else some "a `case` on a sum with more than 256 variants (the tag is one byte)"
  | _, _, .put p _ _ k | _, _, .take (dflt := _) p _ k =>
    if p.contig then k.memWhy else some "`put`/`take` on a non-contiguous place"
  | _, _, .borrowShr p body k =>
    if !p.refOk then
      some "a borrow of a non-contiguous place (a selector under a slice or a pair, or a slice of one)"
    else if !p.contig && !body.VSafe 0 .none then
      some (if p.isRange then "a slice view used other than through its elements (copied, \
          assigned, passed as an owned argument or to a callee that does not use it through its \
          elements, re-borrowed whole)"
        else "a borrow of the pair `p[i], p[j]` used other than through its fields `r.fst`, \
          `r.snd` (copied, assigned or passed whole: it lives at two addresses)")
    else body.memWhy <|> k.memWhy
  | _, _, .borrowMut (t := t) (u := u) p body k =>
    if !p.refOk then
      some "a borrow of a non-contiguous place (a selector under a slice or a pair, or a slice of one)"
    else if !p.contig && !body.VSafe 0 (borrowTl u t) then
      some (if p.isRange then "a slice view used other than through its elements (copied, \
          assigned, passed as an owned argument or to a callee that does not use it through its \
          elements, re-borrowed whole)"
        else "a `&mut` borrow of the pair `p[i], p[j]` used other than through its fields `r.fst`, \
          `r.snd` (copied, assigned or passed whole: it lives at two addresses; a loop writing a \
          field carries the borrow whole)")
    else if p.isRange && !body.HB 0 then
      some "a `&mut` slice borrow whose body fails the hand-back condition Exp.HB (the view written \
        other than through its cells, or not handed back by a certified hand-back constructor)"
    else if !body.Conf (borrowTl u t) then
      some "a `&mut` borrow whose body does not hand back its reference in place (Exp.Conf)"
    else body.memWhy <|> k.memWhy
  | _, _, .callRefB (ps := ps) (r := r) _ _ body args k =>
    match args.memWhy with
    | some m => some m
    | none =>
      if !args.mutOk [] then
        some "a reference call with several `&mut` arguments on one root where a later one goes \
          through a `Slots` cell whose occupancies an earlier one may change (a cell not reached \
          from the root by certified fields only, or a field window overlapping the earlier \
          argument's, RArgs.mutOk)"
      else if !args.viewsOk body then
        some "a callee whose slice parameter is used other than through its elements (copied, \
          assigned, re-borrowed whole, or passed on whole by `&mut` to a callee that does not hand \
          it back exactly, Exp.HBx), or whose `&mut` slice parameter fails the hand-back condition \
          Exp.HBv, or whose parameter for a pair `p[i], p[j]` is used other than through its \
          fields (it lives at two addresses)"
      else if !body.Conf (callTl r args) then
        some "a callee that does not hand back its `&mut` parameters in place (Exp.Conf)"
      else if ps.length + (if resPtr r then 1 else 0) ≤ ABIW then body.memWhy <|> k.memWhy
      else some "a call that passes more than six words: its parameters and a result pointer"
  | _, _, .guard (.valid p _) =>
    if (placeCheck p []).isSome then none
    else some "a checked guard on a place that cannot be checked at run time"
  | _, _, .loop (s := s) N cs _ c body k =>
    if !decide (N < UInt64.size) then
      some "a loop bound of 2^64 or more (the counter is one machine word)"
    else if !cs.distinct then some "a loop whose carried variables are not distinct"
    else if !body.Conf (loopTl s cs) then
      some "a loop body that does not hand back its carried variables in place (Exp.Conf)"
    else c.memWhy <|> body.memWhy <|> k.memWhy

/-! ## Programs -/

/-- The bytes that a reactor step needs above the root before its own frame: none when it hands
back its root in place, and otherwise a temporary of the root's size. -/
def _root_.Millipede.Program.stepTmp (p : Program) : Nat :=
  if p.step.Conf (.whole 0) then 0 else p.State.size

/-- The code of one reactor step. A step that hands back its root in place, as `mp def` steps that
take `&mut` state do, runs on the root and copies nothing. Any other step writes its result to a
temporary right above the root, because the step may read the old root until its end, and the
result is then copied over the root. -/
def stepCode (p : Program) : Stmt :=
  let S := p.State.size
  if p.step.Conf (.whole 0) then lowerM p.step (.whole 0) ⟨[.own 0], S, 0⟩
  else .seq (lowerM p.step .none ⟨[.own 0], S + S, S⟩) (copyM S 0 S)

/-- The main code of a lowered program. It first sets the main activation's base pointer to its
block, and the root lives at offset `0` of that block. `init` builds the root in
place and each step updates it. -/
def lowerProg (p : Program) : Prog :=
  let S := p.State.size
  ⟨.seq (.block BP) (.seq (lowerM p.init .none ⟨[], S, 0⟩) (.while .skip (.imm 1) (stepCode p))),
    FR + max p.init.slotNeed p.step.slotNeed⟩

/-- The memory lowering pass. It refuses programs outside the lowered fragment, with the reason
that `Exp.memWhy` gives. -/
def lower (p : Program) : Except String Prog :=
  if p.init.memOk && p.step.memOk
  then .ok (lowerProg p)
  else .error ("lower: " ++
    (p.init.memWhy <|> p.step.memWhy).getD "outside the lowered fragment (Exp.memOk)")

end Millipede.Flat
