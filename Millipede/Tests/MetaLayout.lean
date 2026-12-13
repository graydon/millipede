module

public import Millipede.Meta
open Millipede

/-!
# Tests of layout descriptions: byte-order fields, bitfields, flag sets and tables

A bitfield of a byte and one of a word each get a getter and a setter whose contracts state the
field's number and the frame, which a caller's proof cites without reasoning about masks. A flag
set of an enum is built and queried through contracts over its model, and a table of 256 entries is
read with a byte. Each refusal below is a breach of a rule of `Meta/Layout.lean` or of the byte
index of `Meta/Check.lean`. The byte-order fields of `Lib/Bytes.lean` are tested in
`Examples/Ipv4.lean` and `Examples/Udp.lean`, which this library cannot import, since its modules
are precompiled and those are not.

The suite has caught a seeded bug: when the clear mask of a setter in `Meta/Layout.lean` kept the
lowest bit of the field, the proof of every setter below failed.
-/

set_option experimental.vcgen true

@[expose] public section

namespace MetaLayout

/-! ## Bitfields -/

/-- A control byte: an enable bit, a mode of three bits and a level of four. -/
mp bitfield Ctl : UInt8 where
  enable : 1
  mode : 3
  level : 4

example := @Ctl.getMode.spec
example := @Ctl.setMode.spec

-- setting the mode keeps the level, which the setter's frame states
mp def withMode (c : Ctl) (m : UInt64) requires m < 8
    ensures Ctl.mode result = m ∧ Ctl.level result = Ctl.level c : Ctl :=
  Ctl.setMode c m

/-- A word of three fields that cover its 64 bits. -/
mp bitfield Wide : UInt64 where
  hi : 32
  mid : 16
  lo : 16

mp def bumpLo (w : Wide) requires Wide.lo w < 65535
    ensures Wide.lo result = Wide.lo w + 1 ∧ Wide.hi result = Wide.hi w : Wide := do
  let lo := Wide.getLo w
  Wide.setLo w (lo + 1)

/-- error: the fields cover 7 bits, but the word has 8; name every bit, with a field for the bits that are reserved -/
#guard_msgs in
mp bitfield Short : UInt8 where
  a : 3
  b : 4

/-- error: a bitfield is a `UInt8` or a `UInt64` -/
#guard_msgs in
mp bitfield Odd : UInt16 where
  a : 16

/-! ## Flag sets -/

/-- The permissions of a mapping. -/
inductive Perm where
  | read
  | write
  | exec
  deriving DecidableEq, Data

mp flags Perms : Perm

example := @Perms.insert.spec
example := @Perms.contains.spec

-- granting reading keeps every other permission
mp def grantRead (s : Perms) ensures Flags.model result Perm.read = true ∧
    Flags.model result Perm.write = Flags.model s Perm.write : Perms :=
  Perms.insert s Perm.read

-- whether a mapping can be both written and executed
mp def writeExec (s : Perms) ensures (result = true ↔
    Flags.model s Perm.write = true ∧ Flags.model s Perm.exec = true) : Bool :=
  Perms.contains s Perm.write && Perms.contains s Perm.exec

/-- An enum without `DecidableEq`. -/
inductive Bare where
  | a
  | b
  deriving Data

/-- error: the enum of a flag set derives `DecidableEq`, which the contracts of its functions use -/
#guard_msgs in
mp flags Bares : Bare

/-! ## Tables -/

/-- The complement of each byte. -/
mp table inv : Arr UInt8 256 := Arr.ofFn fun i => (255 - i).toUInt8

example : inv[3] = 252 := by rw [inv.get 3 (by decide)]; rfl

-- a table of 256 entries is read with a byte, without an obligation
set_option mp.autoProve false in
mp def invert (b : UInt8) ensures result = 255 - b : UInt8 := do
  let t := inv.make ()
  t[b]

mp prove invert by
  intro b
  vcgen [invert]
  all_goals try simp_all [invert.Post, inv.make.Pre, inv.make.Post, inv.get]
  all_goals have := b.toNat_lt; omega

/-- error: a table has between one and 65536 entries -/
#guard_msgs in
mp table empty : Arr UInt64 0 := Arr.ofFn fun i => i.toUInt64

/-- error: the entries of a table are `UInt64` or `UInt8` -/
#guard_msgs in
mp table wrong : Arr Bool 4 := Arr.ofFn fun _ => true

-- a byte indexes only an array of at least 256 elements
/-- error: this expression has type UInt8, but usize is expected -/
#guard_msgs in
mp def small (a : Arr UInt64 4) (b : UInt8) : UInt64 := a[b]

end MetaLayout

end

mp unit
