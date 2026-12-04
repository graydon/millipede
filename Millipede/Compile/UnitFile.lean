module

public import Millipede.Compile.Unit
public import Millipede.Compile.Encode

@[expose] public section

/-!
# The unit file

`UnitFile.write u` encodes a compilation unit as bytes, and `UnitFile.read` decodes them, refusing
with a message every input that is not the encoding of a unit. A file starts with the four bytes
`MPU\0` and the format's version, which is 11, and holds the unit's fields in the order of their
declarations with nothing after them.

The fields are written with the encodings of numbers, strings, lists, lowered programs and C
functions of Millipede/Compile/Encode.lean, and a unit adds those of its configurations of Core
passes and of its sections. A later version adds fields, and the reader refuses a version it does
not know.

`UnitFile.read_write` proves that reading what `write` wrote gives back the unit.
-/

namespace Millipede.UnitFile

open Compile Flat

/-! ## Units -/

/-- A configuration of Core passes. -/
def encConfig (c : Opt.Config) (r : List UInt8) : List UInt8 :=
  encNat c.rounds (encList encStr c.on (encList encStr c.noInline r))

/-- Reads a configuration of Core passes. -/
def decConfig : Dec Opt.Config := Dec.bind decNat fun n => Dec.bind (decList decStr) fun on =>
  Dec.bind (decList decStr) fun noInline => Dec.pure { rounds := n, on, noInline }

theorem decConfig_encConfig (c : Opt.Config) (r : List UInt8) :
    decConfig (encConfig c r) = .ok (c, r) := by
  simp [decConfig, encConfig, Dec.bind, decNat_encNat,
    decList_encList _ (fun x _ r => decStr_encStr x r), Dec.pure]

/-- A lowered program, or the frontend's refusal of it. -/
def encLowered : Except String Lowered → List UInt8 → List UInt8
  | .error e, r => encNat 0 (encStr e r)
  | .ok l, r => encNat 1 (encTab l.tab (encNat l.mainData r))

/-- Reads a lowered program or a refusal. -/
def decLowered : Dec (Except String Lowered) := Dec.bind decNat fun
  | 0 => Dec.bind decStr fun e => Dec.pure (.error e)
  | 1 => Dec.bind decTab fun tab => Dec.bind decNat fun m => Dec.pure (.ok ⟨tab, m⟩)
  | _ => Dec.fail "bad candidate"

theorem decLowered_encLowered (l : Except String Lowered) (r : List UInt8) :
    decLowered (encLowered l r) = .ok (l, r) := by
  cases l <;> simp [decLowered, encLowered, Dec.bind, decNat_encNat, decStr_encStr,
    decTab_encTab, Dec.pure]

/-- A candidate. -/
def encCand (x : Opt.Config × Except String Lowered) (r : List UInt8) : List UInt8 :=
  encConfig x.1 (encLowered x.2 r)

/-- Reads a candidate. -/
def decCand : Dec (Opt.Config × Except String Lowered) :=
  Dec.bind decConfig fun c => Dec.bind decLowered fun l => Dec.pure (c, l)

theorem decCand_encCand (x : Opt.Config × Except String Lowered) (r : List UInt8) :
    decCand (encCand x r) = .ok (x, r) := by
  simp [decCand, encCand, Dec.bind, decConfig_encConfig, decLowered_encLowered, Dec.pure]

/-- A section. -/
def encSec (s : UnitSec (Except String Lowered)) (r : List UInt8) : List UInt8 :=
  encStr s.target (encNat s.stack (encNat s.cost0 (encNat s.cost1
    (encList encCand s.code.cands (encBool s.code.wrap r)))))

/-- Reads a section. -/
def decSec : Dec (UnitSec (Except String Lowered)) :=
  Dec.bind decStr fun target => Dec.bind decNat fun stack => Dec.bind decNat fun cost0 =>
  Dec.bind decNat fun cost1 => Dec.bind (decList decCand) fun cands =>
  Dec.bind decBool fun wrap => Dec.pure { target, stack, cost0, cost1, code := ⟨cands, wrap⟩ }

theorem decSec_encSec (s : UnitSec (Except String Lowered)) (r : List UInt8) :
    decSec (encSec s r) = .ok (s, r) := by
  simp [decSec, encSec, Dec.bind, decNat_encNat, decStr_encStr, decBool_encBool,
    decList_encList _ (fun x _ r => decCand_encCand x r), Dec.pure]

/-- The fields of a unit. -/
def encUnit (u : CompUnit) (r : List UInt8) : List UInt8 :=
  encStr u.name (encStr u.desc (encStr u.safeThm (encList encNat u.widths (encStr u.narrow
    (encList encStr u.externs (encList encCExt u.cExts (encNat u.mainData (encConfig u.opt (encList encSec u.secs r)))))))))

/-- Reads the fields of a unit. -/
def decUnit : Dec CompUnit :=
  Dec.bind decStr fun name => Dec.bind decStr fun desc => Dec.bind decStr fun safeThm =>
  Dec.bind (decList decNat) fun widths => Dec.bind decStr fun narrow =>
  Dec.bind (decList decStr) fun externs => Dec.bind (decList decCExt) fun cExts =>
  Dec.bind decNat fun mainData =>
  Dec.bind decConfig fun opt => Dec.bind (decList decSec) fun secs =>
  Dec.pure { name, desc, safeThm, widths, narrow, externs, cExts, mainData, opt, secs }

theorem decUnit_encUnit (u : CompUnit) (r : List UInt8) : decUnit (encUnit u r) = .ok (u, r) := by
  simp [decUnit, encUnit, Dec.bind, decNat_encNat, decStr_encStr, decConfig_encConfig,
    decList_encList _ (fun x _ r => decNat_encNat x r),
    decList_encList _ (fun x _ r => decStr_encStr x r),
    decList_encList _ (fun x _ r => decCExt_encCExt x r),
    decList_encList _ (fun x _ r => decSec_encSec x r), Dec.pure]

/-- The bytes `MPU\0` that start a unit file. -/
def magic : List UInt8 := [0x4D, 0x50, 0x55, 0x00]

/-- The version of the format that `write` writes and `read` reads. -/
def version : Nat := 11

/-- The unit file of `u`. -/
def write (u : CompUnit) : List UInt8 := magic ++ encNat version (encUnit u [])

/-- Reads a unit file, refusing a file of another format or version, a malformed or truncated
one, and one with bytes after the unit. -/
def read (bs : List UInt8) : Except String CompUnit :=
  if bs.take 4 ≠ magic then .error "unit file: not a unit file (no MPU header)"
  else match decNat (bs.drop 4) with
    | .error e => .error e
    | .ok (v, r) =>
      if v ≠ version then .error s!"unit file: version {v}, but this compiler reads version {version}"
      else match decUnit r with
        | .error e => .error e
        | .ok (u, []) => .ok u
        | .ok (_, _ :: _) => .error "unit file: bytes after the unit"

/-- Reading what `write` wrote gives back the unit. -/
theorem read_write (u : CompUnit) : read (write u) = .ok u := by
  simp [read, write, magic, decNat_encNat, decUnit_encUnit]



/-! ## The reader over a byte array

`readBytes` is what `mpc` runs. It decodes a `ByteArray` in place with an index, where `read` needs
the file as a `List UInt8` that takes sixteen bytes of memory per byte of the file, and
`readBytes_eq_read` proves that the two give the same result. Every decoder `fX` below reads what
the decoder `decX` above reads, as `Reads decX fX`, and the proof of each follows its definition. -/

/-- A decoder over a byte array, which reads a value starting at an index and returns it with the
index after it. -/
abbrev FDec (α : Type) := ByteArray → Nat → Except String (α × Nat)

/-- Runs `d`, then the decoder that `k` makes of its value. -/
@[inline] def FDec.bind {α β : Type} (d : FDec α) (k : α → FDec β) : FDec β := fun b i =>
  match d b i with
  | .ok (a, j) => k a b j
  | .error e => .error e

/-- Returns `a` and reads nothing. -/
@[inline] def FDec.pure {α : Type} (a : α) : FDec α := fun _ i => .ok (a, i)

/-- Refuses the input with message `m`. -/
@[inline] def FDec.fail {α : Type} (m : String) : FDec α := fun _ _ => .error ("unit file: " ++ m)

/-- The bytes of `b` as a list. -/
abbrev bytesOf (b : ByteArray) : List UInt8 := b.data.toList

theorem length_bytesOf (b : ByteArray) : (bytesOf b).length = b.size := by
  exact Array.length_toList

/-- The decoders `d` and `f` give the same result on `b` from index `i`: the same value and the
same rest of the input, or the same refusal. -/
def ReadsAt {α : Type} (d : Dec α) (f : FDec α) (b : ByteArray) (i : Nat) : Prop :=
  match d ((bytesOf b).drop i), f b i with
  | .ok (a, r), .ok (a', j) => a = a' ∧ j ≤ b.size ∧ r = (bytesOf b).drop j
  | .error e, .error e' => e = e'
  | _, _ => False

/-- `f` reads what `d` reads, from every index in the array. -/
def Reads {α : Type} (d : Dec α) (f : FDec α) : Prop :=
  ∀ (b : ByteArray) (i : Nat), i ≤ b.size → ReadsAt d f b i

theorem Reads.pure {α : Type} (a : α) : Reads (Dec.pure a) (FDec.pure a) := by
  intro b i hi
  simp [ReadsAt, Dec.pure, FDec.pure, hi]

theorem Reads.fail {α : Type} (m : String) : Reads (Dec.fail (α := α) m) (FDec.fail m) := by
  intro b i hi
  simp [ReadsAt, Dec.fail, FDec.fail]

theorem Reads.bind {α β : Type} {d : Dec α} {f : FDec α} {k : α → Dec β} {g : α → FDec β}
    (hd : Reads d f) (hk : ∀ a, Reads (k a) (g a)) : Reads (Dec.bind d k) (FDec.bind f g) := by
  intro b i hi
  have h := hd b i hi
  unfold ReadsAt at h ⊢
  simp only [Dec.bind, FDec.bind]
  cases h1 : d ((bytesOf b).drop i) with
  | error e =>
    cases h2 : f b i <;> simp_all
  | ok p =>
    obtain ⟨a, r⟩ := p
    cases h2 : f b i with
    | error e => simp_all
    | ok q =>
      obtain ⟨a', j⟩ := q
      simp only [h1, h2] at h
      obtain ⟨rfl, hj, rfl⟩ := h
      exact hk a b j hj

/-- A byte. -/
def fByte : FDec UInt8 := fun b i =>
  if h : i < b.size then .ok (b[i], i + 1) else .error "unit file: truncated"

/-- Reads a LEB128 number. -/
def fNat (b : ByteArray) (i : Nat) : Except String (Nat × Nat) :=
  if h : i < b.size then
    if b[i] < 128 then .ok (b[i].toNat, i + 1)
    else match fNat b (i + 1) with
      | .ok (m, j) => .ok (b[i].toNat - 128 + 128 * m, j)
      | .error e => .error e
  else .error "unit file: truncated"
termination_by b.size - i

theorem reads_nat : Reads decNat fNat := by
  intro b
  suffices ∀ k i, b.size - i = k → i ≤ b.size → ReadsAt decNat fNat b i from
    fun i hi => this _ i rfl hi
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk hi
    unfold ReadsAt
    rw [fNat]
    by_cases h : i < b.size
    · have h' : i < (bytesOf b).length := by rwa [length_bytesOf]
      have hb : (bytesOf b)[i] = b[i] := by rfl
      simp only [h, dite_true, List.drop_eq_getElem_cons h', hb, decNat]
      by_cases hx : b[i] < 128
      · simp [hx, Nat.succ_le_of_lt h, bytesOf]
      · have := ih (b.size - (i + 1)) (by omega) (i + 1) rfl (by omega)
        unfold ReadsAt at this
        simp only [hx, ite_false]
        rcases h1 : decNat ((bytesOf b).drop (i + 1)) with e | ⟨m, r⟩ <;>
          rcases h2 : fNat b (i + 1) with e' | ⟨m', j⟩ <;> simp_all
    · have : (bytesOf b).drop i = [] := List.drop_of_length_le (by rw [length_bytesOf]; omega)
      simp [h, this, decNat]

/-- Reads a word, refusing a number of 2^64 or more. -/
def fU64 : FDec UInt64 := FDec.bind fNat fun n =>
  if n < UInt64.size then FDec.pure (UInt64.ofNat n) else FDec.fail "word out of range"

theorem reads_u64 : Reads decU64 fU64 := by
  refine Reads.bind reads_nat fun n => ?_
  by_cases h : n < UInt64.size <;> simp only [h, ite_true, ite_false]
  · exact Reads.pure _
  · exact Reads.fail _

/-- Reads a Boolean. -/
def fBool : FDec Bool := FDec.bind fNat fun
  | 0 => FDec.pure false
  | 1 => FDec.pure true
  | _ => FDec.fail "bad Boolean"

theorem reads_bool : Reads decBool fBool := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.pure _
  | 1 => exact Reads.pure _
  | _ + 2 => exact Reads.fail _

/-- Reads `n` items, adding them to the front of `acc`, which holds the items read so far in
reverse, and returns the whole list in order. A loop over the items needs no stack. -/
def fItemsAux {α : Type} (d : FDec α) : Nat → List α → FDec (List α)
  | 0, acc => FDec.pure acc.reverse
  | n + 1, acc => FDec.bind d fun x => fItemsAux d n (x :: acc)

/-- Reads a list. -/
def fList {α : Type} (d : FDec α) : FDec (List α) := FDec.bind fNat fun n => fItemsAux d n []

theorem Dec.bind_pure {α : Type} (d : Dec α) : Dec.bind d Dec.pure = d := by
  funext bs
  simp only [Dec.bind]
  cases d bs with
  | error e => rfl
  | ok p => rfl

theorem reads_itemsAux {α : Type} {d : Dec α} {f : FDec α} (h : Reads d f) :
    ∀ (n : Nat) (acc : List α),
      Reads (Dec.bind (decItems d n) fun xs => Dec.pure (acc.reverse ++ xs)) (fItemsAux f n acc) := by
  intro n
  induction n with
  | zero =>
    intro acc
    have e : (Dec.bind (decItems d 0) fun xs => Dec.pure (acc.reverse ++ xs)) =
        Dec.pure acc.reverse := by
      funext bs; simp [decItems, Dec.bind, Dec.pure]
    rw [e]
    exact Reads.pure _
  | succ n ih =>
    intro acc
    have e : (Dec.bind (decItems d (n + 1)) fun xs => Dec.pure (acc.reverse ++ xs)) =
        Dec.bind d fun x => Dec.bind (decItems d n) fun xs => Dec.pure ((x :: acc).reverse ++ xs) := by
      funext bs
      simp only [decItems, Dec.bind]
      cases d bs with
      | error e => rfl
      | ok p =>
        obtain ⟨x, r⟩ := p
        simp only
        cases decItems d n r with
        | error e => rfl
        | ok q => simp [Dec.pure]
    rw [e]
    exact Reads.bind h fun x => ih (x :: acc)

theorem reads_list {α : Type} {d : Dec α} {f : FDec α} (h : Reads d f) :
    Reads (decList d) (fList f) :=
  Reads.bind reads_nat fun n => by
    have := reads_itemsAux h n []
    simpa [Dec.bind_pure] using this

/-- Reads a byte string of known length, which is the bytes from the index on. -/
def fBytesN (n : Nat) : FDec (List UInt8) := fun b i =>
  if i + n ≤ b.size then .ok ((b.extract i (i + n)).data.toList, i + n)
  else .error "unit file: truncated"

theorem extract_bytes (b : ByteArray) (i n : Nat) :
    (b.extract i (i + n)).data.toList = ((bytesOf b).drop i).take n := by
  simp [ByteArray.data_extract, bytesOf]

theorem reads_bytesN (n : Nat) : Reads (decItems decByte n) (fBytesN n) := by
  intro b
  induction n with
  | zero =>
    intro i hi
    simp [ReadsAt, decItems, Dec.pure, fBytesN, hi]
  | succ n ih =>
    intro i hi
    by_cases h : i < b.size
    · have h' : i < (bytesOf b).length := by rwa [length_bytesOf]
      have := ih (i + 1) (by omega)
      unfold ReadsAt at this ⊢
      simp only [List.drop_eq_getElem_cons h', decItems, Dec.bind, decByte]
      by_cases hle : i + (n + 1) ≤ b.size
      · have hle' : i + 1 + n ≤ b.size := by omega
        simp only [fBytesN, hle', ite_true, extract_bytes] at this
        simp only [fBytesN, hle, ite_true, extract_bytes]
        have e : i + (n + 1) = i + 1 + n := by omega
        rcases h1 : decItems decByte n (List.drop (i + 1) (bytesOf b)) with e' | ⟨xs, r⟩
        · simp [h1] at this
        · simp only [h1] at this ⊢
          obtain ⟨rfl, hj, rfl⟩ := this
          simp [List.take_succ_cons, List.drop_eq_getElem_cons h', Dec.pure, e, hle', bytesOf]
      · have hle' : ¬ i + 1 + n ≤ b.size := by omega
        simp only [fBytesN, hle', ite_false] at this
        simp only [fBytesN, hle, ite_false]
        rcases h1 : decItems decByte n (List.drop (i + 1) (bytesOf b)) with e' | ⟨xs, r⟩
        · simp [h1] at this ⊢; exact this
        · simp [h1] at this
    · have : (bytesOf b).drop i = [] := List.drop_of_length_le (by rw [length_bytesOf]; omega)
      have hle : ¬ i + (n + 1) ≤ b.size := by omega
      simp [ReadsAt, this, decItems, Dec.bind, decByte, fBytesN, hle]

/-- Reads a list of bytes. -/
def fBytes : FDec (List UInt8) := FDec.bind fNat fBytesN

theorem reads_bytes : Reads (decList decByte) fBytes := Reads.bind reads_nat reads_bytesN

/-- Reads a string, refusing bytes that are not UTF-8. -/
def fStr : FDec String := FDec.bind fBytes fun bs =>
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | some s => FDec.pure s
  | none => FDec.fail "a string that is not UTF-8"

theorem reads_str : Reads decStr fStr := by
  refine Reads.bind reads_bytes fun bs => ?_
  cases String.fromUTF8? ⟨bs.toArray⟩
  · exact Reads.fail _
  · exact Reads.pure _

/-- Reads an operand. -/
def fOperand : FDec Operand := FDec.bind fNat fun
  | 0 => FDec.bind fNat fun x => FDec.pure (.slot x)
  | 1 => FDec.bind fU64 fun w => FDec.pure (.imm w)
  | _ => FDec.fail "bad operand"

theorem reads_operand : Reads decOperand fOperand := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.bind reads_nat fun x => Reads.pure _
  | 1 => exact Reads.bind reads_u64 fun x => Reads.pure _
  | _ + 2 => exact Reads.fail _

/-- Reads a binary operation. -/
def fBinOp : FDec Flat.BinOp := FDec.bind fNat fun n =>
  match opOfTag? n with
  | some op => FDec.pure op
  | none => FDec.fail "bad binary operation"

theorem reads_binOp : Reads decBinOp fBinOp := by
  refine Reads.bind reads_nat fun n => ?_
  cases opOfTag? n
  · exact Reads.fail _
  · exact Reads.pure _

/-- Reads a tick. -/
def fTick : FDec Tick := FDec.bind fNat fun
  | 0 => FDec.bind fNat fun w => FDec.pure (.atom w)
  | 1 => FDec.pure .let_
  | 2 => FDec.pure .ite
  | 3 => FDec.pure .prim
  | 4 => FDec.pure .div
  | 5 => FDec.bind fNat fun w => FDec.pure (.loop w)
  | 6 => FDec.bind fNat fun w => FDec.pure (.iter w)
  | 7 => FDec.bind fNat fun w => FDec.pure (.call w)
  | 8 => FDec.bind fNat fun w => FDec.pure (.ctor w)
  | 9 => FDec.bind fNat fun w => FDec.pure (.match_ w)
  | 10 => FDec.bind fNat fun d => FDec.bind fNat fun n => FDec.pure (.ext d n)
  | 11 => FDec.bind fNat fun d => FDec.bind fNat fun w => FDec.pure (.mem d w)
  | 12 => FDec.bind fNat fun d => FDec.pure (.ref d)
  | 13 => FDec.bind fNat fun d => FDec.bind fNat fun n => FDec.bind fNat fun w =>
    FDec.pure (.callR d n w)
  | 14 => FDec.bind fNat fun w => FDec.pure (.words w)
  | _ => FDec.fail "bad tick"

theorem reads_tick : Reads decTick fTick := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.bind reads_nat fun w => Reads.pure _
  | 1 => exact Reads.pure _
  | 2 => exact Reads.pure _
  | 3 => exact Reads.pure _
  | 4 => exact Reads.pure _
  | 5 => exact Reads.bind reads_nat fun w => Reads.pure _
  | 6 => exact Reads.bind reads_nat fun w => Reads.pure _
  | 7 => exact Reads.bind reads_nat fun w => Reads.pure _
  | 8 => exact Reads.bind reads_nat fun w => Reads.pure _
  | 9 => exact Reads.bind reads_nat fun w => Reads.pure _
  | 10 => exact Reads.bind reads_nat fun d => Reads.bind reads_nat fun n => Reads.pure _
  | 11 => exact Reads.bind reads_nat fun d => Reads.bind reads_nat fun n => Reads.pure _
  | 12 => exact Reads.bind reads_nat fun d => Reads.pure _
  | 13 => exact Reads.bind reads_nat fun d => Reads.bind reads_nat fun n =>
    Reads.bind reads_nat fun w => Reads.pure _
  | 14 => exact Reads.bind reads_nat fun w => Reads.pure _
  | _ + 15 => exact Reads.fail _

/-- Reads an extern argument. -/
def fExtArg : FDec ExtArg := FDec.bind fNat fun
  | 0 => FDec.bind fOperand fun a => FDec.pure (.word a)
  | 1 => FDec.bind fBytes fun bs => FDec.pure (.bytes bs)
  | 2 => FDec.bind fOperand fun a => FDec.bind fOperand fun n => FDec.pure (.mem a n)
  | 3 => FDec.bind fNat fun cap => FDec.pure (.out cap)
  | 4 => FDec.bind fOperand fun a => FDec.bind fOperand fun cap => FDec.pure (.outMem a cap)
  | 5 => FDec.bind fOperand fun a => FDec.pure (.wordOut a)
  | _ => FDec.fail "bad extern argument"

theorem reads_extArg : Reads decExtArg fExtArg := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.bind reads_operand fun a => Reads.pure _
  | 1 => exact Reads.bind reads_bytes fun a => Reads.pure _
  | 2 => exact Reads.bind reads_operand fun a => Reads.bind reads_operand fun n => Reads.pure _
  | 3 => exact Reads.bind reads_nat fun a => Reads.pure _
  | 4 => exact Reads.bind reads_operand fun a => Reads.bind reads_operand fun n => Reads.pure _
  | 5 => exact Reads.bind reads_operand fun a => Reads.pure _
  | _ + 6 => exact Reads.fail _

/-- Reads a memory width. -/
def fWidth : FDec Flat.Width := FDec.bind fNat fun
  | 0 => FDec.pure .w8
  | 1 => FDec.pure .w64
  | _ => FDec.fail "bad width"

theorem reads_width : Reads decWidth fWidth := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.pure _
  | 1 => exact Reads.pure _
  | _ + 2 => exact Reads.fail _

/-- Reads a statement nested at most `f` deep. -/
def fStmt : Nat → FDec Tab.Stmt
  | 0 => FDec.fail "a statement nested deeper than its file says"
  | f + 1 => FDec.bind fNat fun
    | 0 => FDec.pure .skip
    | 1 => FDec.bind (fStmt f) fun a => FDec.bind (fStmt f) fun b => FDec.pure (.seq a b)
    | 2 => FDec.bind fNat fun x => FDec.bind fOperand fun a => FDec.pure (.mov x a)
    | 3 => FDec.bind fBinOp fun op => FDec.bind fNat fun x => FDec.bind fOperand fun a =>
      FDec.bind fOperand fun b => FDec.pure (.bin op x a b)
    | 4 => FDec.bind fWidth fun w => FDec.bind fNat fun x => FDec.bind fOperand fun a =>
      FDec.bind fU64 fun off => FDec.pure (.load w x a off)
    | 5 => FDec.bind fWidth fun w => FDec.bind fOperand fun a => FDec.bind fU64 fun off =>
      FDec.bind fOperand fun b => FDec.pure (.store w a off b)
    | 6 => FDec.bind fOperand fun c => FDec.bind (fStmt f) fun a =>
      FDec.bind (fStmt f) fun b => FDec.pure (.ite c a b)
    | 7 => FDec.bind (fStmt f) fun a => FDec.bind fOperand fun c =>
      FDec.bind (fStmt f) fun b => FDec.pure (.while a c b)
    | 8 => FDec.bind fNat fun g => FDec.bind (fList fOperand) fun args =>
      FDec.bind fNat fun dst => FDec.pure (.call g args dst)
    | 9 => FDec.bind fStr fun sym => FDec.bind fBool fun nr => FDec.bind fNat fun x =>
      FDec.bind (fList fExtArg) fun args => FDec.bind fNat fun c =>
        FDec.pure (.ext sym nr x args (optOfNat c))
    | 10 => FDec.bind fTick fun t => FDec.pure (.tick t)
    | 11 => FDec.bind fNat fun x => FDec.pure (.block x)
    | _ => FDec.fail "bad statement"

theorem reads_stmt : ∀ f, Reads (decStmt f) (fStmt f)
  | 0 => Reads.fail _
  | f + 1 => by
    refine Reads.bind reads_nat fun n => ?_
    have ih := reads_stmt f
    have ho := reads_list reads_operand
    match n with
    | 0 => exact Reads.pure _
    | 1 => exact Reads.bind ih fun a => Reads.bind ih fun b => Reads.pure _
    | 2 => exact Reads.bind reads_nat fun x => Reads.bind reads_operand fun a => Reads.pure _
    | 3 => exact Reads.bind reads_binOp fun op => Reads.bind reads_nat fun x =>
      Reads.bind reads_operand fun a => Reads.bind reads_operand fun b => Reads.pure _
    | 4 => exact Reads.bind reads_width fun w => Reads.bind reads_nat fun x =>
      Reads.bind reads_operand fun a => Reads.bind reads_u64 fun off => Reads.pure _
    | 5 => exact Reads.bind reads_width fun w => Reads.bind reads_operand fun a =>
      Reads.bind reads_u64 fun off => Reads.bind reads_operand fun b => Reads.pure _
    | 6 => exact Reads.bind reads_operand fun c => Reads.bind ih fun a =>
      Reads.bind ih fun b => Reads.pure _
    | 7 => exact Reads.bind ih fun a => Reads.bind reads_operand fun c =>
      Reads.bind ih fun b => Reads.pure _
    | 8 => exact Reads.bind reads_nat fun g => Reads.bind ho fun args =>
      Reads.bind reads_nat fun dst => Reads.pure _
    | 9 => exact Reads.bind reads_str fun sym => Reads.bind reads_bool fun nr =>
      Reads.bind reads_nat fun x => Reads.bind (reads_list reads_extArg) fun args =>
      Reads.bind reads_nat fun c => Reads.pure _
    | 10 => exact Reads.bind reads_tick fun t => Reads.pure _
    | 11 => exact Reads.bind reads_nat fun x => Reads.pure _
    | _ + 12 => exact Reads.fail _


/-- Reads a statement with the depth before it. -/
def fTop : FDec Tab.Stmt := FDec.bind fNat fStmt

theorem reads_top : Reads decTop fTop := Reads.bind reads_nat reads_stmt

/-- Reads a function of the table. -/
def fFn : FDec Tab.Fn :=
  FDec.bind fStr fun name => FDec.bind fNat fun frame =>
  FDec.bind fTop fun body =>
  FDec.bind (fList fOperand) fun ret => FDec.bind fNat fun words =>
  FDec.bind fNat fun data => FDec.pure { name, frame, body, ret, words, data }

theorem reads_fn : Reads decFn fFn :=
  Reads.bind reads_str fun _ => Reads.bind reads_nat fun _ =>
  Reads.bind reads_top fun _ =>
  Reads.bind (reads_list reads_operand) fun _ => Reads.bind reads_nat fun _ =>
  Reads.bind reads_nat fun _ => Reads.pure _

/-- Reads a program in table form. -/
def fTab : FDec Tab.Prog :=
  FDec.bind (fList fFn) fun funs => FDec.bind fTop fun main => FDec.bind fNat fun frame =>
  FDec.pure { funs, main, frame }

theorem reads_tab : Reads decTab fTab :=
  Reads.bind (reads_list reads_fn) fun _ => Reads.bind reads_top fun _ =>
  Reads.bind reads_nat fun _ => Reads.pure _

/-- Reads a configuration of Core passes. -/
def fConfig : FDec Opt.Config := FDec.bind fNat fun n => FDec.bind (fList fStr) fun on =>
  FDec.bind (fList fStr) fun noInline => FDec.pure { rounds := n, on, noInline }

theorem reads_config : Reads decConfig fConfig :=
  Reads.bind reads_nat fun _ => Reads.bind (reads_list reads_str) fun _ =>
  Reads.bind (reads_list reads_str) fun _ => Reads.pure _

/-- Reads a lowered program or a refusal. -/
def fLowered : FDec (Except String Lowered) := FDec.bind fNat fun
  | 0 => FDec.bind fStr fun e => FDec.pure (.error e)
  | 1 => FDec.bind fTab fun tab => FDec.bind fNat fun m => FDec.pure (.ok ⟨tab, m⟩)
  | _ => FDec.fail "bad candidate"

theorem reads_lowered : Reads decLowered fLowered := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.bind reads_str fun e => Reads.pure _
  | 1 => exact Reads.bind reads_tab fun tab => Reads.bind reads_nat fun m => Reads.pure _
  | _ + 2 => exact Reads.fail _

/-- Reads a candidate. -/
def fCand : FDec (Opt.Config × Except String Lowered) :=
  FDec.bind fConfig fun c => FDec.bind fLowered fun l => FDec.pure (c, l)

theorem reads_cand : Reads decCand fCand :=
  Reads.bind reads_config fun _ => Reads.bind reads_lowered fun _ => Reads.pure _

/-- Reads a section. -/
def fSec : FDec (UnitSec (Except String Lowered)) :=
  FDec.bind fStr fun target => FDec.bind fNat fun stack => FDec.bind fNat fun cost0 =>
  FDec.bind fNat fun cost1 => FDec.bind (fList fCand) fun cands =>
  FDec.bind fBool fun wrap => FDec.pure { target, stack, cost0, cost1, code := ⟨cands, wrap⟩ }

theorem reads_sec : Reads decSec fSec :=
  Reads.bind reads_str fun _ => Reads.bind reads_nat fun _ => Reads.bind reads_nat fun _ =>
  Reads.bind reads_nat fun _ => Reads.bind (reads_list reads_cand) fun _ =>
  Reads.bind reads_bool fun _ => Reads.pure _

/-- Reads a cost expression nested at most `f` deep. -/
def fCost : Nat → FDec CostExp
  | 0 => FDec.fail "a cost nested deeper than its file says"
  | f + 1 => FDec.bind fNat fun
    | 0 => FDec.bind fNat fun n => FDec.pure (.const n)
    | 1 => FDec.bind fNat fun i => FDec.bind fStr fun x => FDec.pure (.word i x)
    | 2 => FDec.bind fNat fun j => FDec.bind fStr fun x => FDec.pure (.len j x)
    | 3 => FDec.bind (fCost f) fun a => FDec.bind (fCost f) fun b => FDec.pure (.add a b)
    | 4 => FDec.bind (fCost f) fun a => FDec.bind (fCost f) fun b => FDec.pure (.mul a b)
    | _ => FDec.fail "bad cost"

theorem reads_cost : ∀ f, Reads (decCost f) (fCost f)
  | 0 => Reads.fail _
  | f + 1 => by
    refine Reads.bind reads_nat fun n => ?_
    have ih := reads_cost f
    match n with
    | 0 => exact Reads.bind reads_nat fun _ => Reads.pure _
    | 1 => exact Reads.bind reads_nat fun _ => Reads.bind reads_str fun _ => Reads.pure _
    | 2 => exact Reads.bind reads_nat fun _ => Reads.bind reads_str fun _ => Reads.pure _
    | 3 => exact Reads.bind ih fun _ => Reads.bind ih fun _ => Reads.pure _
    | 4 => exact Reads.bind ih fun _ => Reads.bind ih fun _ => Reads.pure _
    | _ + 5 => exact Reads.fail _

/-- Reads a declared cost or its absence. -/
def fOptCost : FDec (Option CostExp) := FDec.bind fNat fun
  | 0 => FDec.pure none
  | 1 => FDec.bind fNat fun f => FDec.bind (fCost f) fun e => FDec.pure (some e)
  | _ => FDec.fail "bad declared cost"

theorem reads_optCost : Reads decOptCost fOptCost := by
  refine Reads.bind reads_nat fun n => ?_
  match n with
  | 0 => exact Reads.pure _
  | 1 => exact Reads.bind reads_nat fun f => Reads.bind (reads_cost f) fun _ => Reads.pure _
  | _ + 2 => exact Reads.fail _

/-- Reads a C function. -/
def fCExt : FDec (String × CExt) :=
  FDec.bind fStr fun sym => FDec.bind fOptCost fun cost => FDec.bind fNat fun stack =>
  FDec.pure (sym, { cost, stack := optOfNat stack })

theorem reads_cext : Reads decCExt fCExt :=
  Reads.bind reads_str fun _ => Reads.bind reads_optCost fun _ => Reads.bind reads_nat fun _ =>
  Reads.pure _

/-- Reads the fields of a unit. -/
def fUnit : FDec CompUnit :=
  FDec.bind fStr fun name => FDec.bind fStr fun desc => FDec.bind fStr fun safeThm =>
  FDec.bind (fList fNat) fun widths => FDec.bind fStr fun narrow =>
  FDec.bind (fList fStr) fun externs => FDec.bind (fList fCExt) fun cExts =>
  FDec.bind fNat fun mainData =>
  FDec.bind fConfig fun opt => FDec.bind (fList fSec) fun secs =>
  FDec.pure { name, desc, safeThm, widths, narrow, externs, cExts, mainData, opt, secs }

theorem reads_unit : Reads decUnit fUnit :=
  Reads.bind reads_str fun _ => Reads.bind reads_str fun _ => Reads.bind reads_str fun _ =>
  Reads.bind (reads_list reads_nat) fun _ => Reads.bind reads_str fun _ =>
  Reads.bind (reads_list reads_str) fun _ => Reads.bind (reads_list reads_cext) fun _ =>
  Reads.bind reads_nat fun _ => Reads.bind reads_config fun _ => Reads.bind (reads_list reads_sec) fun _ => Reads.pure _

/-- The unit file of `u`, as a byte array. -/
def writeBytes (u : CompUnit) : ByteArray := ⟨(write u).toArray⟩

/-- Reads a unit file from a byte array. -/
def readBytes (b : ByteArray) : Except String CompUnit :=
  if (b.extract 0 4).data.toList ≠ magic then .error "unit file: not a unit file (no MPU header)"
  else match fNat b 4 with
    | .error e => .error e
    | .ok (v, j) =>
      if v ≠ version then .error s!"unit file: version {v}, but this compiler reads version {version}"
      else match fUnit b j with
        | .error e => .error e
        | .ok (u, k) => if k < b.size then .error "unit file: bytes after the unit" else .ok u

/-- `readBytes` gives the result of `read` on the bytes of the array. -/
theorem readBytes_eq_read (b : ByteArray) : readBytes b = read (bytesOf b) := by
  have ht : (b.extract 0 4).data.toList = (bytesOf b).take 4 := by
    simp [ByteArray.data_extract, bytesOf]
  unfold readBytes read
  rw [ht]
  by_cases hm : (bytesOf b).take 4 = magic
  · have h4 : 4 ≤ b.size := by
      have := congrArg List.length hm
      simp [magic] at this
      omega
    have hn := reads_nat b 4 h4
    unfold ReadsAt at hn
    simp only [hm, ne_eq, not_true_eq_false, ite_false]
    rcases h1 : decNat ((bytesOf b).drop 4) with e | ⟨v, r⟩ <;>
      rcases h2 : fNat b 4 with e' | ⟨v', j⟩ <;> simp_all
    obtain ⟨rfl, hj, rfl⟩ := hn
    by_cases hv : v = version
    · have hu := reads_unit b j hj
      unfold ReadsAt at hu
      simp only [hv]
      rcases h3 : decUnit ((bytesOf b).drop j) with e | ⟨u, r⟩ <;>
        rcases h4 : fUnit b j with e' | ⟨u', k⟩ <;> simp_all
      obtain ⟨rfl, hk, rfl⟩ := hu
      rcases h5 : List.drop k (bytesOf b) with _ | ⟨x, xs⟩
      · have : ¬ k < b.size := by
          intro hlt
          have := List.drop_eq_getElem_cons (l := bytesOf b) (i := k) (by rwa [length_bytesOf])
          rw [h5] at this; simp at this
        simp [this]
      · have : k < b.size := by
          refine Decidable.byContradiction fun hlt => ?_
          have : List.drop k (bytesOf b) = [] :=
            List.drop_of_length_le (by rw [length_bytesOf]; omega)
          rw [h5] at this; simp at this
        simp [this]
    · simp [hv]
  · simp [hm]

end Millipede.UnitFile
