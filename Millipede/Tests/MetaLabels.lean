module

public import Millipede.Meta
public import Millipede.Target.Target
public import Millipede.Lib.Writer

set_option experimental.vcgen true

open Millipede

/-!
# Tests of the public length of a slice

A slice's length is public whatever the label of its elements, and a slice is cut only at public
bounds. `sumAll` takes a slice of secret bytes and bounds its loop by the slice's length, and
`firstOf`, `localSum`, `viaRef`, `mutLocal` and `viaRefMut` pass slices of a parameter, a local
array (even one assigned whole) and an array behind a shared or exclusive reference to it.
`clipped` cuts a slice at a secret count after releasing the count with `publicCount`, a small
function that releases.

The refusals are seeded breaches: `cutSecret` cuts a slice at a secret count, and `branchElem`
branches on a secret element of a slice whose length is public. Deleting the check in
`Meta/Label.lean` that refuses each makes its `#guard_msgs` fail. The module ends with `mp unit`,
so Core's check, which the proof covers, accepts the functions that the elaborator accepts.
-/


namespace SliceLen

-- a slice of secret bytes has a public length, which bounds a loop
mp def sumAll (a : &[Secret UInt8]) : Secret UInt64 := do
  let mut acc := 0
  for i in 0...<min a.len 4096 do
    acc := acc +% a[i].toUInt64
  acc

-- the length of a slice of secret bytes is public
mp def lenOf (a : &[Secret UInt8]) : usize := a.len

-- a slice of a slice parameter at public bounds is passed to a slice parameter
mp def firstOf (a : &[Secret UInt8]) (n : usize) requires n ≤ a.len : Secret UInt64 :=
  sumAll (&a[0...<n])

-- a slice of a secret array bound by `let`, at public bounds, is passed to a slice parameter
mp def localSum (k : Secret UInt8) : Secret UInt64 := do
  let mut buf : Arr (Secret UInt8) 4 := .replicate _ 0
  buf[0] := k
  buf[3] := k
  sumAll (&buf[1...<4])

-- a slice of an array behind a shared reference has public length and passes to a slice parameter
mp def viaRef (r : &Arr (Secret UInt8) 4) : Secret UInt64 :=
  sumAll (&r[1...<4])

-- a slice of a secret `let mut` array assigned whole still has public length
mp def mutLocal (k : Secret UInt8) : Secret UInt64 := do
  let mut buf : Arr (Secret UInt8) 4 := .replicate _ 0
  let acc := sumAll (&buf[0...<2])
  buf := #v[k, k, k, k]
  acc +% sumAll (&buf[1...<4])

-- a slice of an array behind an exclusive reference
mp def viaRefMut (r : &mut Arr (Secret UInt8) 4) (k : Secret UInt8) : Secret UInt64 := do
  r[0] := k
  sumAll (&r[0...<4])

/-- error: in `SliceLen.cutSecret`, a bound of a slice, whose length is public, has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def cutSecret (a : &[Secret UInt8]) (n : Secret usize) requires n ≤ a.len : Secret UInt64 :=
  sumAll (&a[0...<n])

-- a count released in a small function of its own
mp def publicCount (n : Secret usize) : usize := declassify n

-- the same cut, at a count that has been released
mp def clipped (a : &[Secret UInt8]) (n : Secret usize) : Secret UInt64 := do
  let m := publicCount n
  if m ≤ a.len then
    return sumAll (&a[0...<m])
  0

/-- error: in `SliceLen.branchElem`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def branchElem (a : &[Secret UInt8]) requires 1 ≤ a.len : UInt64 :=
  if a[0] == 0 then 1 else 0

end SliceLen

/-! ### MetaLabels -/

/-!
# Tests of labels

`mix` adds a secret to a public word and gives a secret, `copyOut` writes a secret through an
exclusive reference whose target is secret, `pick` branches on a public condition, `reveal`
declassifies, `accumulate` infers that an unlabelled `let mut` holds a secret, and `trust`
endorses a value of the integrity lattice `Trust`. `Level` is a lattice whose releases need a
capability of class `release`, which `open` holds.

Each refusal below is a seeded breach: a secret returned as public, passed to a public parameter,
written through a public reference, written under a secret branch or after a `return` under one,
bound by a `let` labelled public, or sent to an extern; an extern called under a secret branch;
in constant-time mode, a secret branch condition, loop bound, array index, divisor, operand of
`&&`, and argument of a function that was not checked in constant-time mode; `declassify` of an
integrity label and `endorse` of a secrecy one; a release without the capability its lattice
names; two lattices in one function; and a label on a type ascription.

`ctSelect` is generic over a label variable `ℓ`. A call at public arguments gives a public word,
and a call with a secret mask a secret one, which `selectLeak` returns as public and is refused.
A body that writes an `ℓ` value to a public place, or branches on one in constant-time mode, is
refused, since `ℓ` may be secret. A slice parameter's length is public whatever its elements'
label, so `lenOf` gives it as public and `ctEqLen` branches on it, and so is the length of a slice
of one at public bounds, which `cutLen` gives. A slice is not cut at a secret count, so `cutLeak`,
which would return its length as public, and `cutPass`, which would pass it to a slice parameter,
are refused.
Deleting the check in `Meta/Label.lean` that refuses each makes its `#guard_msgs` fail.

Core's semantics runs the constant-time comparison `ctEq4` on pairs of secrets and takes as many
steps on each, which `earlyEq4`, with an early exit, does not. The last test checks that every
target's variable-latency operations are among those constant-time mode refuses.
-/


namespace MetaLabels

public mp def mix (k : Secret UInt64) (n : UInt64) : Secret UInt64 := k +% n

mp def copyOut (k : Secret UInt64) (out : &mut Secret UInt64) : Unit := do
  out := k ^^^ 1

public mp def pick (c : Bool) (k : Secret UInt64) : Secret UInt64 := if c then k else 0

mp def reveal (k : Secret UInt64) : UInt64 := declassify (mix k 1)

mp def accumulate (a : &Arr (Secret UInt64) 4) : Secret UInt64 := do
  let mut acc := 0
  for x in a do
    acc := acc ^^^ x
  acc

mp def trust (x : Labeled Trust.untrusted UInt64) : UInt64 := endorse x

-- the labels are erased: the Core signatures and the normal forms see plain words
example : mix.sig = { params := [.u64, .u64], result := .u64 } := rfl
#check (accumulate.safe : accumulate.SafeGoal)

/-- error: in `MetaLabels.leak`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def leak (k : Secret UInt64) : UInt64 := k

/-- error: in `MetaLabels.leakArg`, argument 1 of `MetaLabels.pick` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def leakArg (k : Secret UInt64) : Secret UInt64 := pick (k == 0) k

/-- error: in `MetaLabels.leakOut`, the value assigned to `out` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def leakOut (k : Secret UInt64) (out : &mut UInt64) : Unit := do
  out := k

/-- error: in `MetaLabels.implicit`, the value assigned to `out` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def implicit (k : Secret UInt64) (out : &mut UInt64) : Unit := do
  if k == 0 then
    out := 1

/-- error: in `MetaLabels.early`, the value assigned to `out` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def early (k : Secret UInt64) (out : &mut UInt64) : Unit := do
  if k == 0 then
    return
  out := 1

/-- error: in `MetaLabels.through`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def through (k : Secret UInt64) : UInt64 := do
  let x := k +% 1
  let y := x
  y

/-- error: in `MetaLabels.pinned`, the value bound to `p` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def pinned (k : Secret UInt64) : Secret UInt64 := do
  let p : Public UInt64 := k
  p

/-! ## Externs -/

mp extern c "mp_send" send (b : UInt64) effects [net] : UInt64
mp extern c "mp_key" readKey (slot : UInt64) : Secret UInt64

/-- error: in `MetaLabels.sendKey`, argument 1 of `MetaLabels.send` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def sendKey (net : &Cap "net") : Unit := do
  let k := readKey 0
  let _ := send k

/-- error: in `MetaLabels.sendIf`, the call of `MetaLabels.send`, an event of the world that shows it was made, has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def sendIf (net : &Cap "net") (k : Secret UInt64) : Unit := do
  if k == 0 then
    let _ := send 1

/-! ## Constant-time mode -/

set_option mp.constantTime true

variable {ℓ : Secrecy}

-- `a` where `mask` is all ones and `b` where it is zero, at any label of secrecy
mp def ctSelect (mask a b : Labeled ℓ UInt64) : Labeled ℓ UInt64 := (a &&& mask) ||| (b &&& ~~~mask)

-- the whole product of two secret words, which constant-time mode allows: the high word into `hi`
-- and the low word as the result
set_option mp.autoProve false in
mp def mulWide (a b : Secret UInt64) (hi : &mut Secret UInt64)
    ensures hi' * 2 ^ 64 + result = a * b : Secret UInt64 := do
  hi := mulHi a b
  a *% b

mp prove mulWide by
  intro a b hi
  vcgen [mulWide]
  simp only [mulWide.Post]
  exact (toNat_mul_wide a b).symm

/-- error: `mulHi` applies to words; widen the operands with `toUInt64` first -/
#guard_msgs in
mp def mulHiByte (a b : UInt8) : UInt8 := mulHi a b

-- at public arguments the result is public, and at a secret one it is secret
mp def selectPublic (mask a b : UInt64) : UInt64 := ctSelect mask a b
mp def selectSecret (mask a b : Secret UInt64) : Secret UInt64 := ctSelect mask a b

/-- error: in `MetaLabels.selectLeak`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def selectLeak (mask : Secret UInt64) (a b : UInt64) : UInt64 := ctSelect mask a b

/-- error: in `MetaLabels.leakVar`, the value assigned to `out` has the label `ℓ`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def leakVar (k : Labeled ℓ UInt64) (out : &mut UInt64) : Unit := do
  out := k

/-- error: `MetaLabels.ctBranchVar` is checked in constant-time mode, but the condition of an `if` has the label `ℓ`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctBranchVar (k : Labeled ℓ UInt64) : Labeled ℓ UInt64 := if k == 0 then 1 else 2

-- a slice parameter's length is public, so constant-time mode branches and loops on it
mp def ctEqLen (a b : &[Secret UInt8]) : Secret UInt64 := do
  if a.len != b.len then
    return 0
  let mut acc := 0
  for i in 0...<min a.len 64 do
    acc := acc ||| (a[i] ^^^ b[i]).toUInt64
  acc

public mp def lenOf (a : &[Secret UInt8]) : usize := a.len

mp def cutLen (a : &[Secret UInt8]) requires 2 ≤ a.len : usize := do
  let s := &a[0...<2]
  s.len

/-- error: in `MetaLabels.cutLeak`, a bound of a slice, whose length is public, has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
set_option mp.constantTime false in
public mp def cutLeak (a : &[Secret UInt8]) (n : Secret usize) requires n ≤ a.len : usize := do
  let s := &a[0...<n]
  s.len

/-- error: in `MetaLabels.cutPass`, a bound of a slice, whose length is public, has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
set_option mp.constantTime false in
public mp def cutPass (a : &[Secret UInt8]) (n : Secret usize) requires n ≤ a.len : usize :=
  lenOf (&a[0...<n])

/-- error: `MetaLabels.ctBranch` is checked in constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctBranch (k : Secret UInt64) : Secret UInt64 := if k == 0 then 1 else 2

/-- error: `MetaLabels.ctLoop` is checked in constant-time mode, but the operand of `min`, which is compared and branched on, has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctLoop (n : Secret usize) : Secret UInt64 := do
  let mut acc := 0
  for _ in 0...<min n 8 do
    acc := acc +% 1
  acc

/-- error: `MetaLabels.ctIndex` is checked in constant-time mode, but an array index has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctIndex (a : &Arr UInt64 4) (i : Secret usize) requires i < 4 : Secret UInt64 := a[i]

/-- error: `MetaLabels.ctDiv` is checked in constant-time mode, but an operand of `/`, whose time on some target depends on it, has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctDiv (k : Secret UInt64) : Secret UInt64 := k / 3

/-- error: `MetaLabels.ctAnd` is checked in constant-time mode, but the left operand of `&&` or `||`, which decides whether the right one runs, has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctAnd (k : Secret Bool) (c : Bool) : Secret Bool := k && c

/-- error: `MetaLabels.ctCall` is checked in constant-time mode, but argument 1 of `MetaLabels.mix`, which was not checked in constant-time mode, has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctCall (k : Secret UInt64) : Secret UInt64 := mix k 1

mp def ctEq4 (a b : &Arr (Secret UInt64) 4) : Secret UInt64 := do
  let mut acc := 0
  for i in 0...<4 do
    acc := acc ||| (a[i] ^^^ b[i])
  acc

set_option mp.constantTime false

-- the same comparison with an early exit, which only constant-time mode refuses
mp def earlyEq4 (a b : &Arr (Secret UInt64) 4) : Secret UInt64 := do
  for i in 0...<4 do
    if a[i] != b[i] then return 1
  0

/-- The number of steps Core's semantics takes to run the body of `f` on `args`. -/
@[expose] public def stepsOf (f : Core.Fn) (args : List Core.Val) : Option Nat :=
  match Core.entryCells f.sig.params args 0 with
  | some entry =>
    let start : Core.State :=
      { cells := entry.params.reverse ++ entry.targets.reverse, world := [], steps := 0 }
    (f.body.eval ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ start).map (·.state.steps)
  | none => none

/-- Arrays of four words that differ from `[1, 2, 3, 4]` at a different position each, or not at
all, as the secrets of runs to compare. -/
@[expose] public def secretPairs : List (List Core.Val × List Core.Val) :=
  let base := [1, 2, 3, 4]
  let words := fun (ws : List Nat) => Core.Val.agg (ws.map (.u64 ·))
  (List.range 5).map fun k =>
    ([words base, words base], [words base, words (base.set k 0)])

/-- Whether both runs of `pair` finish, and `f` takes as many steps on each. -/
@[expose] public def sameSteps (f : Core.Fn) (pair : List Core.Val × List Core.Val) : Bool :=
  (stepsOf f pair.2).isSome && stepsOf f pair.1 == stepsOf f pair.2

-- the constant-time comparison takes as many steps on every pair of secrets, and the one with an
-- early exit does not, so the count would notice a secret branch the checker missed
example : secretPairs.all (sameSteps ctEq4.core) = true := by with_unfolding_all decide
example : secretPairs.all (sameSteps earlyEq4.core) = false := by with_unfolding_all decide
example : secretPairs.all (fun pair => (stepsOf earlyEq4.core pair.2).isSome) = true := by
  with_unfolding_all decide

/-! ## Releases and lattices -/

/-- Two levels whose releases need a capability of class `release`. -/
public inductive Level where
  | low
  | high
  deriving DecidableEq

/-- `low` flows to everything, and `high` only to itself. -/
@[expose] public def Level.le : Level → Level → Bool
  | .low, _ => true
  | .high, .high => true
  | .high, .low => false

public instance : LabelLattice Level where
  le := Level.le
  join a b := if a == .high || b == .high then .high else .low
  bot := .low
  release := some "release"

mp def «open» (rel : &Cap "release") (x : Labeled Level.high UInt64) : UInt64 := declassify rel x

/-- error: `Millipede.declassify` of a label of `Level` takes a capability of class `release` first -/
#guard_msgs in
mp def openFree (x : Labeled Level.high UInt64) : UInt64 := declassify x

/-- error: `Millipede.declassify` of a label of `Level` needs a capability of class `release`, which `net` does not cover -/
#guard_msgs in
mp def openNet (net : &Cap "net") (x : Labeled Level.high UInt64) : UInt64 := declassify net x

/-- error: the labels of `Trust` are of integrity, which `endorse` lowers, not `declassify` -/
#guard_msgs in
mp def trustWrong (x : Labeled Trust.untrusted UInt64) : UInt64 := declassify x

/-- error: the labels of `Secrecy` are of secrecy, which `declassify` lowers, not `endorse` -/
#guard_msgs in
mp def revealWrong (k : Secret UInt64) : UInt64 := endorse k

/-- error: one function mixes labels of `Secrecy` and of `Level`, but its labels are drawn from one lattice -/
#guard_msgs in
mp def twoLattices (k : Secret UInt64) (x : Labeled Level.high UInt64) : Secret UInt64 := k

/-- error: a label is written on a parameter, a result, a `let` or an extern, not on a type ascription -/
#guard_msgs in
mp def ascribed (k : UInt64) : Secret UInt64 := (k : Secret UInt64)

/-! ## Targets -/

#guard toolchains.all fun t => t.variableLatency.all (ctVariableLatency.contains ·)

/-! ## Constant-time `Reader` and `StickyWriter` -/

section ReaderStickyCT

set_option mp.constantTime true

variable {ℓ : Secrecy}

-- A `Reader (Labeled ℓ UInt8)` parameter and `r.takeReader n` keep public window bounds while
-- element reads (`r.peek`, `r[i]`) carry `ℓ`.
mp def ctReaderSum (r : &mut Reader (Labeled ℓ UInt8)) (n : usize) requires n ≤ r.len :
    Labeled ℓ UInt8 := do
  let mut sub := r.takeReader n
  let mut acc : Labeled ℓ UInt8 := 0
  if sub.len > 0 then
    acc := acc ^^^ sub.peek
    for i in 0...<min sub.len 16 do
      acc := acc ^^^ sub[i]
  acc

-- Local `s.reader` and `s.stickyWriter` over secret bytes: `r.len`, `w.put`, `w.ok`, and `w.finish`
-- all work in constant-time mode.
mp def ctLocalReaderSticky (s : &[Secret UInt8]) (out : &mut [Secret UInt8]) :
    Result Unit usize := do
  let mut r := s.reader
  let mut w := out.stickyWriter
  for i in 0...<min r.len 16 do
    w.put r[i]
  w.finish

/-- error: `MetaLabels.ctBranchReaderPeek` is checked in constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctBranchReaderPeek (r : &mut Reader (Secret UInt8)) requires 1 ≤ r.len :
    Secret UInt8 :=
  if r.peek == 0 then 1 else 0

/-- error: `MetaLabels.ctIndexReaderElem` is checked in constant-time mode, but an array index has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctIndexReaderElem (r : &mut Reader (Secret UInt8)) (tbl : &Arr UInt8 256)
    requires 1 ≤ r.len : Secret UInt8 :=
  tbl[r[0].toUsize]

/-- error: `MetaLabels.ctBranchSubReader` is checked in constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def ctBranchSubReader (r : &mut Reader (Secret UInt8)) (n : usize)
    requires 1 ≤ n ∧ n ≤ r.len : Secret UInt8 := do
  let mut sub := r.takeReader n
  if sub[0] == 0 then 1 else 0

end ReaderStickyCT

/-! ## Per-field `Secret` in `mp struct` (Track 1D) -/

section PerFieldStruct

set_option mp.constantTime true

public structure ReactorKeys where
  encKey : Arr (Secret UInt8) 32
  seqNo : UInt64
  deriving Data

public structure ReactorRoot where
  pubPort : UInt64
  pubCounter : UInt64
  secByte : Secret UInt8
  secKey : Arr (Secret UInt8) 32
  keys : ReactorKeys
  deriving Data

mp def bumpPublic (x : &mut UInt64) : Unit := do
  x := x +% 1

mp def xorSecretByte (key : &mut Arr (Secret UInt8) 32) (k : Secret UInt8) : Unit := do
  key[0] := key[0] ^^^ k

mp def reactorSubStep (net : &Cap "net") (r : &mut ReactorRoot) : Unit := do
  if r.pubCounter < 10 then
    let _ := send r.pubPort
    bumpPublic (&mut r.pubCounter)

-- Public I/O on public fields compiles cleanly without `declassify` while secret fields remain
-- `.secret` and can be written or borrowed mutably.
public mp def reactorStep (net : &Cap "net") (r : &mut ReactorRoot) (k : Secret UInt8)
    (key : &Arr (Secret UInt8) 32) : Unit := do
  if r.pubCounter == 0 then
    let _ := send r.pubPort
  r.secByte := k
  r.keys.encKey[0] := key[0]
  xorSecretByte (&mut r.secKey) k
  bumpPublic (&mut r.pubCounter)
  reactorSubStep (&net) (&mut r)

/-- error: in `MetaLabels.reactorLeakSecField`, argument 1 of `MetaLabels.send` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def reactorLeakSecField (net : &Cap "net") (r : &mut ReactorRoot) : Unit := do
  let _ := send r.secByte.toUInt64

/-- error: in `MetaLabels.reactorLeakSecKey`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def reactorLeakSecKey (r : &ReactorRoot) : UInt8 :=
  r.secKey[0]

/-- error: in `MetaLabels.reactorTaintPubField`, the value assigned to `r` has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def reactorTaintPubField (r : &mut ReactorRoot) (k : Secret UInt8) : Unit := do
  r.pubCounter := k.toUInt64

/-- error: `MetaLabels.reactorBranchSecField` is checked in constant-time mode, but the condition of an `if` has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def reactorBranchSecField (r : &ReactorRoot) : Secret UInt8 :=
  if r.secByte == 0 then 1 else 0

public mp def takePubByte (x : &mut UInt8) : Unit := do
  x := 0

/-- error: in `MetaLabels.reactorBorrowLeak`, `r`, lent to `MetaLabels.takePubByte`, has the label `Secrecy.secret`, which does not flow to `Secrecy.public` -/
#guard_msgs in
public mp def reactorBorrowLeak (r : &mut ReactorRoot) : Unit := do
  takePubByte (&mut r.secByte)

-- Indexing an array by a public field of a per-field Secret struct succeeds, while indexing by
-- a secret field is refused in constant-time mode.
public mp def reactorIndexPubField (r : &ReactorRoot) (tbl : &Arr UInt8 256)
    (i : usize) requires i < 256 : UInt8 :=
  if r.pubCounter == 0 then tbl[i] else 0

/-- error: `MetaLabels.reactorIndexSecField` is checked in constant-time mode, but an array index has the label `Secrecy.secret`, so its time would depend on a secret -/
#guard_msgs in
public mp def reactorIndexSecField (r : &ReactorRoot) (tbl : &Arr UInt8 256) : Secret UInt8 :=
  tbl[r.secByte.toUsize]

end PerFieldStruct

/-! ## Static Core CT & declassification audit (D3) -/

section CtAuditTests

open Millipede.LabelCheck

-- `coreReleases` finds only `reveal`, and `coreReleasesAllowed` enforces the exact allowlist.
example : coreReleases [ctEq4.core, reveal.core] = [reveal.core.name] := by
  with_unfolding_all decide
example : coreReleasesAllowed [ctEq4.core, reveal.core] [reveal.core.name] = true := by
  with_unfolding_all decide
example : coreReleasesAllowed [ctEq4.core, reveal.core] [] = false := by
  with_unfolding_all decide

-- `ctCheck` accepts `ctEq4.core` (constant-time) and rejects `earlyEq4.core` (secret branch).
example :
    (ctCheck ⟨fun _ => none, .leaf true⟩
      (entryCells ctEq4.core.sig.params [.leaf true, .leaf true]) false ctEq4.core.body).isOk = true := by
  with_unfolding_all decide

example :
    (ctCheck ⟨fun _ => none, .leaf true⟩
      (entryCells earlyEq4.core.sig.params [.leaf true, .leaf true]) false earlyEq4.core.body).isOk = false := by
  with_unfolding_all decide

-- `ctPlaceOk` accepts public array indexing and rejects secret array indexing.
example : ctPlaceOk [⟨.leaf false, false⟩, ⟨.leaf false, false⟩] (.index (.var 0) (.var 1)) = true := rfl
example : ctPlaceOk [⟨.leaf false, false⟩, ⟨.leaf true, false⟩] (.index (.var 0) (.var 1)) = false := rfl

end CtAuditTests

section CorePerFieldTests

open Millipede.Core
open Millipede.LabelCheck

private def perFieldStructTy : Core.Ty :=
  .struct (.cons (.scalar .usize) (.cons (.scalar .u8) .nil)) false

private def perFieldStructLabels (resSecret : Bool) : FnLabels :=
  { vars := 0
    params := [{ secret := true }]
    finals := []
    result := { secret := resSecret }
    effectful := false
    slices := [false]
    paramTrees := [some (.node {} [.leaf {}, .leaf { secret := true }])]
    finalTrees := []
    resultTree := some (.leaf { secret := resSecret }) }

private def perFieldReadFn (fieldIdx : Nat) : Fn :=
  { name := "perFieldRead"
    sig := { params := [perFieldStructTy], result := .scalar .u8 }
    body := .read (.field (.var 0) fieldIdx) }

-- Reading public field 0 to a public return passes Core `fnOk`.
example : (fnOk (fun _ => none) (perFieldReadFn 0) (perFieldStructLabels false)).isOk = true := by
  with_unfolding_all decide

-- Reading secret field 1 to a public return is refused by Core `fnOk`.
example : (fnOk (fun _ => none) (perFieldReadFn 1) (perFieldStructLabels false)).isOk = false := by
  with_unfolding_all decide

-- Branching on secret field 1 and returning a public result is refused by Core `fnOk`.
private def perFieldBranchLeakFn : Fn :=
  { name := "perFieldBranchLeak"
    sig := { params := [perFieldStructTy], result := .scalar .u8 }
    body :=
      .letIn (.scalar .u8) (.read (.field (.var 0) 1))
        (.letIn (.scalar .bool) (.bin .eq .u8 (.var 0) (.lit .u8 0))
          (.ite (.var 0)
            (.atom (.lit .u8 1))
            (.atom (.lit .u8 2)))) }

example : (fnOk (fun _ => none) perFieldBranchLeakFn (perFieldStructLabels false)).isOk = false := by
  with_unfolding_all decide

-- Indexing a slice by public field 0 passes Core `fnOk`, while indexing by secret field 1 is refused.
private def perFieldSliceIndexFn (fieldIdx : Nat) : Fn :=
  { name := "perFieldSliceIndex"
    sig := { params := [perFieldStructTy, .slice false (.scalar .u8)], result := .scalar .u8 }
    body :=
      .letIn (.scalar .usize) (.read (.field (.var 1) fieldIdx))
        (.read (.index (.var 1) (.var 0))) }

private def perFieldSliceLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := false }]
    finals := []
    result := { secret := false }
    effectful := false
    slices := [false, true]
    paramTrees := [some (.node {} [.leaf {}, .leaf { secret := true }]), some (.leaf {})]
    finalTrees := []
    resultTree := some (.leaf { secret := false }) }

example : (fnOk (fun _ => none) (perFieldSliceIndexFn 0) perFieldSliceLabels).isOk = true := by
  with_unfolding_all decide

example : (fnOk (fun _ => none) (perFieldSliceIndexFn 1) perFieldSliceLabels).isOk = false := by
  with_unfolding_all decide

end CorePerFieldTests

section CoreSecretArrayLenTests

open Millipede.Core
open Millipede.LabelCheck

private def secretU8PublicUsizeLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }]
    finals := []
    result := { secret := false }
    effectful := false
    slices := [false]
    paramTrees := [some (.leaf { secret := true })]
    finalTrees := []
    resultTree := some (.leaf { secret := false }) }

private def secretArr4Ty : Core.Ty := .arr (.scalar .u8) 4

private def mkSecretArr4 (varIdx : Nat) : Core.Exp :=
  .mk secretArr4Ty [.var varIdx, .var varIdx, .var varIdx, .var varIdx]

-- Reading `.len` of a secret local array returns a public `usize` without `release`.
private def secretLocalArrLenFn : Fn :=
  { name := "secretLocalArrLen"
    sig := { params := [.scalar .u8], result := .scalar .usize }
    body := .letIn secretArr4Ty (mkSecretArr4 0) (.len (.var 0)) }

example : (fnOk (fun _ => none) secretLocalArrLenFn secretU8PublicUsizeLabels).isOk = true := by
  with_unfolding_all decide

-- Whole-writing and borrowing a secret local array preserves its fixed length.
private def secretLocalArrAssignBorrowLenFn : Fn :=
  { name := "secretLocalArrAssignBorrowLen"
    sig := { params := [.scalar .u8], result := .scalar .usize }
    body :=
      .letIn secretArr4Ty (mkSecretArr4 0)
        (.seq (.assign (.var 0) (mkSecretArr4 1))
          (.letIn (.ref false secretArr4Ty) (.borrow false (.var 0))
            (.len (.deref (.var 0))))) }

example :
    (fnOk (fun _ => none) secretLocalArrAssignBorrowLenFn secretU8PublicUsizeLabels).isOk = true := by
  with_unfolding_all decide

-- Lending a slice of a secret local array to a slice-taking callee passes without `release`.
private def sliceLenLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }]
    finals := []
    result := { secret := false }
    effectful := false
    slices := [true]
    paramTrees := [some (.leaf { secret := true })]
    finalTrees := []
    resultTree := some (.leaf { secret := false }) }

private def sliceLenSig : Sig :=
  { params := [.slice false (.scalar .u8)], result := .scalar .usize }

private def lendSecretLocalSliceFn : Fn :=
  { name := "lendSecretLocalSlice"
    sig := { params := [.scalar .u8], result := .scalar .usize }
    body :=
      .letIn secretArr4Ty (mkSecretArr4 0)
        (.letIn (.slice false (.scalar .u8)) (.slice false (.var 0) (.lit .usize 0) (.lit .usize 2))
          (.call (.fn "sliceLen") sliceLenSig [.var 0])) }

private def lendSecretCalleeMap : Callee → Option FnLabels
  | .fn "sliceLen" => some sliceLenLabels
  | _ => none

example :
    (fnOk lendSecretCalleeMap lendSecretLocalSliceFn secretU8PublicUsizeLabels).isOk = true := by
  with_unfolding_all decide

-- Returning a secret element from the local array as public is still refused.
private def secretU8PublicU8Labels : FnLabels :=
  { vars := 0
    params := [{ secret := true }]
    finals := []
    result := { secret := false }
    effectful := false
    slices := [false]
    paramTrees := [some (.leaf { secret := true })]
    finalTrees := []
    resultTree := some (.leaf { secret := false }) }

private def secretLocalArrElemLeakFn : Fn :=
  { name := "secretLocalArrElemLeak"
    sig := { params := [.scalar .u8], result := .scalar .u8 }
    body := .letIn secretArr4Ty (mkSecretArr4 0) (.read (.index (.var 0) (.lit .usize 0))) }

example : (fnOk (fun _ => none) secretLocalArrElemLeakFn secretU8PublicU8Labels).isOk = false := by
  with_unfolding_all decide

-- Slicing a secret local array at a secret bound makes the slice length secret.
private def secretBoundSliceLenFn : Fn :=
  { name := "secretBoundSliceLen"
    sig := { params := [.scalar .u8, .scalar .usize], result := .scalar .usize }
    body :=
      .letIn secretArr4Ty (mkSecretArr4 0)
        (.letIn (.slice false (.scalar .u8)) (.slice false (.var 0) (.lit .usize 0) (.var 2))
          (.len (.var 0))) }

private def secretU8SecretUsizePublicUsizeLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := true }]
    finals := []
    result := { secret := false }
    effectful := false
    slices := [false, false]
    paramTrees := [some (.leaf { secret := true }), some (.leaf { secret := true })]
    finalTrees := []
    resultTree := some (.leaf { secret := false }) }

example :
    (fnOk (fun _ => none) secretBoundSliceLenFn secretU8SecretUsizePublicUsizeLabels).isOk = false := by
  with_unfolding_all decide

end CoreSecretArrayLenTests

end MetaLabels

mp unit
