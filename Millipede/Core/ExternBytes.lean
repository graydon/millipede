module

public import Millipede.Core.SemProofs

/-!
# Extern calls that move bytes

An extern such as `read` or `write` passes a byte slice, which crosses the call as its length
word and its bytes. An exclusive byte slice takes the answer's bytes from the front and keeps its
old bytes past them, and any run of bytes is an array of bytes, so such a call is never stuck on
what the answer writes. This file states how Core's extern call treats a byte slice, so that the
triple `mp extern` proves of an extern that moves bytes evaluates the call by `simp` without
unfolding the layout of an array.

`externParam_bytes` gives the parameter of a byte slice, `ofBytes_bytes` reads any run of bytes
back as an array of bytes, and `externFinals_bytes` lays the answer over an exclusive byte slice
as `layBytes` says.
-/

namespace Millipede.Core

/-- The Core value of a byte. -/
@[expose]
public def byteVal (b : UInt8) : Val :=
  .scalar .u8 b.toNat

/-- Two runs of bytes with the same values are the same bytes. -/
@[simp]
public theorem map_byteVal_inj {first second : List UInt8} :
    first.map byteVal = second.map byteVal ↔ first = second :=
  List.map_inj_right fun _ _ same => UInt8.toNat_inj.mp (Val.scalar.inj same).2

/-- An array of `n` bytes holds a run of bytes exactly when the run has `n` bytes. -/
@[simp]
public theorem exists_vector_bytes {n : Nat} {bytes : List UInt8} :
    (∃ a : Vector UInt8 n, a.toList.map byteVal = bytes.map byteVal) ↔ bytes.length = n := by
  constructor
  · rintro ⟨a, same⟩
    rw [map_byteVal_inj] at same
    rw [← same, Vector.length_toList]
  · intro length
    exact ⟨⟨bytes.toArray, by simpa using length⟩, by simp⟩

/-- An array of `n` elements holds a list exactly when the list has `n` elements. -/
@[simp]
public theorem exists_vector_toList {α : Type} {n : Nat} {l : List α} :
    (∃ a : Vector α n, a.toList = l) ↔ l.length = n := by
  constructor
  · rintro ⟨a, same⟩
    rw [← same, Vector.length_toList]
  · intro length
    exact ⟨⟨l.toArray, by simpa using length⟩, by simp⟩

/-- The bytes an exclusive buffer that held `old` holds after a call whose answer writes `out`:
the first `old.length` bytes of `out`, then the bytes of `old` past them, as `externFinals` lays
them. -/
@[expose]
public def layBytes (old out : List UInt8) : List UInt8 :=
  out.take old.length ++ old.drop (out.take old.length).length

@[simp, grind =]
public theorem layBytes_length (old out : List UInt8) : (layBytes old out).length = old.length := by
  simp only [layBytes, List.length_append, List.length_take, List.length_drop]
  omega

/-- `l.mapM f` gives the list of `g` of each element when `f` gives `g` of each. -/
private theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_eq_some_map f g l (fun b hb => h b (by simp [hb]))]
    rfl

/-- A byte is encoded as itself. -/
private theorem encode_byte (width : Width) (b : UInt8) :
    (Ty.scalar .u8).encode width (byteVal b) = some [b] := by
  simp [byteVal, Ty.encode, Scalar.size, Scalar.bytes, Memory.natBytes, b.toNat_lt]

/-- An array of bytes is encoded as its bytes. -/
private theorem encode_bytes (width : Width) (bytes : List UInt8) :
    (Ty.arr (.scalar .u8) bytes.length).encode width (.agg (bytes.map byteVal)) = some bytes := by
  rw [Ty.encode]
  simp only [List.length_map, ↓reduceIte]
  rw [List.mapM_map,
    mapM_eq_some_map (Ty.encode width (Ty.scalar .u8) ∘ byteVal) (fun b => [b]) _
      (fun b _ => encode_byte width b)]
  simp only [Option.map_some, Option.some.injEq]
  induction bytes <;> simp_all

/-- Any run of bytes decodes as the array of those bytes. -/
private theorem decode_bytes (width : Width) (bytes : List UInt8) :
    (Ty.arr (.scalar .u8) bytes.length).decode width bytes = some (.agg (bytes.map byteVal)) := by
  have stride : (Ty.scalar .u8).size width = 1 := by simp [Ty.size, Ty.shape, Scalar.bytes]
  simp only [Ty.decode, stride, Nat.mul_one]
  rw [mapM_eq_some_map _ (fun i => byteVal bytes[i]!)]
  · -- the bytes read one at a time are the list's elements
    simp only [Option.map_some, Option.some.injEq, Val.agg.injEq]
    apply List.ext_getElem (by simp)
    intro i _ inMap
    have lt : i < bytes.length := by simpa using inMap
    simp [List.getElem?_eq_getElem lt]
  · -- the window of one byte at `i` holds element `i`
    intro i inRange
    simp only [List.mem_range] at inRange
    have dropped : bytes.drop i = bytes[i] :: bytes.drop (i + 1) :=
      List.drop_eq_getElem_cons inRange
    rw [Layout.window, dropped]
    simp only [Scalar.bytes, List.take_succ_cons, List.take_zero, Layout.bytesToNat]
    simp [byteVal, Scalar.size, getElem!_pos, inRange, bytes[i].toNat_lt]

/-- Any run of bytes is the encoding of exactly the array of those bytes. -/
@[simp]
public theorem ofBytes_bytes (width : Width) (bytes : List UInt8) :
    (Ty.arr (.scalar .u8) bytes.length).ofBytes? width bytes = some (.agg (bytes.map byteVal)) := by
  simp [Ty.ofBytes?, decode_bytes, encode_bytes]

/-- A byte slice crosses an extern call as its length word and its bytes. -/
@[simp]
public theorem externParam_bytes (width : Width) (exclusive : Bool) (bytes : List UInt8) :
    externParam width (.slice exclusive (.scalar .u8)) (.agg (bytes.map byteVal)) =
      some ⟨[bytes.length], some (.arr (.scalar .u8) bytes.length), bytes, exclusive⟩ := by
  simp only [externParam, List.length_map, encode_bytes, Option.map_some]

@[simp]
public theorem externFinals_nil (width : Width) (out : List UInt8) :
    externFinals width [] out = some ⟨[], out⟩ :=
  rfl

/-- A parameter that the callee may not write takes none of the answer's bytes. -/
@[simp]
public theorem externFinals_shared {width : Width} {words : List Nat} {passes : Option Ty}
    {bytes out : List UInt8} {params : List ExternParam} :
    externFinals width (⟨words, passes, bytes, false⟩ :: params) out =
      externFinals width params out := by
  cases passes <;> rfl

/-- The answer's bytes laid over an exclusive byte slice give it the bytes `layBytes` says, and
the parameters after it take the answer's bytes past the slice's length. -/
@[simp]
public theorem externFinals_bytes (width : Width) (bytes out : List UInt8)
    (params : List ExternParam) :
    externFinals width
        (⟨[bytes.length], some (.arr (.scalar .u8) bytes.length), bytes, true⟩ :: params) out =
      (externFinals width params (out.drop bytes.length)).map fun later =>
        { later with finals := .agg ((layBytes bytes out).map byteVal) :: later.finals } := by
  have laid := ofBytes_bytes width (layBytes bytes out)
  rw [layBytes_length, layBytes] at laid
  simp only [externFinals, laid]
  cases externFinals width params (out.drop bytes.length) <;> rfl

end Millipede.Core
