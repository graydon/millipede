module

public import Millipede.Examples.Crypto.CtA

/-!
# Constant-time code: message tags and a key that never reaches the network

This module checks message tags with the functions of `CtA`, whose bodies it does not see: their
declarations publish the labels of their parameters and results, and `mp def` checks each call
against them. The tag is a toy in the shape of Poly1305 and no secure MAC: a polynomial hash of
the message modulo `2^64` at a point taken from the first ChaCha20 block of a key and a nonce,
plus another word of that block. `checkTag` compares the tag it computes with the one it
receives in constant time and releases only whether they are equal. `ctEqBytes` is generic over
its label, so `isHello` compares public strings with it and gets a public answer.

The second part sends over the network. `keyWord` reads a word of a key, which is secret, and
`netSend` sends a public word, so `sendChecked` may send a message and a check word released
from the key, and `sendKey`, which passes the key itself to `netSend`, is refused.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Ct

open Millipede

-- The one-time key of the message tags: the first ChaCha20 block of `key` and `nonce`.
mp def oneTimeKey (key : &Arr (Secret UInt64) 8) (nonce : &Arr UInt64 3)
    (otk : &mut Arr (Secret UInt64) 16) : Unit := do
  let mut st : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  chachaState (&key) 0 (&nonce) (&mut st)
  chachaBlock (&st) (&mut otk)

-- A polynomial hash of the bytes of `msg` at the point `r`, modulo `2^64`.
mp def polyHash (r : Secret UInt64) (msg : &[UInt8]) : Secret UInt64 := do
  let mut h := 0
  for b in msg do
    h := (h +% b.toUInt64) *% r
  h

-- The eight bytes of `h`, the least significant first.
set_option mp.autoProve false in
mp def wordBytes (h : Secret UInt64) (out : &mut Arr (Secret UInt8) 8) : Unit := do
  for i in 0...<8 do
    out[i] := ((h >>> (i.toUInt64 * 8)) &&& 255).toUInt8

mp prove wordBytes by
  intro h out
  vcgen [wordBytes, wordBytes.Pre, wordBytes.Post] invariants
    · fun _ _ (_ : Option Empty × Vector UInt8 8) => True
  -- the counter stays below 8, and a word masked to its low byte is below 256
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [wordBytes.Post, UInt64.toNat_and]
  all_goals first | omega | grind [Nat.and_le_right]

-- The tag of `msg` under `key` and `nonce`.
mp def macTag (key : &Arr (Secret UInt64) 8) (nonce : &Arr UInt64 3) (msg : &[UInt8])
    (tag : &mut Arr (Secret UInt8) 8) : Unit := do
  let mut otk : Arr (Secret UInt64) 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  oneTimeKey (&key) (&nonce) (&mut otk)
  let h := polyHash (otk[0] ||| (otk[1] <<< 32)) msg
  wordBytes (h +% (otk[2] ||| (otk[3] <<< 32))) (&mut tag)

-- Whether `received` is the tag of `msg` under `key` and `nonce`. The tags are compared in
-- constant time, and only the answer is released.
mp def checkTag (key : &Arr (Secret UInt64) 8) (nonce : &Arr UInt64 3) (msg : &[UInt8])
    (received : &Arr UInt8 8) : Bool := do
  let mut expected : Arr (Secret UInt8) 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  macTag (&key) (&nonce) msg (&mut expected)
  declassify (ctEqBytes (&expected) (&received)) != 0

-- Whether the message `msg` is the greeting `hello`. Both are public, so `ctEqBytes` gives a
-- public answer at this call, and no release is needed.
mp def isHello (msg hello : &[UInt8]) : Bool := ctEqBytes msg hello != 0

-- At secret arguments the answer of `ctEqBytes` is secret, so it is not a public `Bool`.
/--
error: in `Millipede.Examples.Ct.leakyCheck`, the value of the body has the label `Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs in
public mp def leakyCheck (a b : &[Secret UInt8]) : Bool := ctEqBytes a b != 0

set_option mp.constantTime false

mp extern c "mp_net_send" netSend (b : UInt64) effects [net] : UInt64
mp extern c "mp_key_word" keyWord (slot : UInt64) : Secret UInt64

-- Send the message word `msg` and a check word that mixes it with the key word in `slot`; only
-- the check word is released from the key.
mp def sendChecked (net : &Cap "net") (slot msg : UInt64) : Unit := do
  let k := keyWord slot
  let check := declassify ((msg +% k) *% (k ||| 1))
  let _ := netSend msg
  let _ := netSend check

-- The key itself does not reach `netSend`.
/--
error: in `Millipede.Examples.Ct.sendKey`, argument 1 of `Millipede.Examples.Ct.netSend` has the label `Secrecy.secret`, which does not flow to `Secrecy.public`
-/
#guard_msgs in
public mp def sendKey (net : &Cap "net") (slot : UInt64) : Unit := do
  let k := keyWord slot
  let _ := netSend k

end Millipede.Examples.Ct

mp unit
