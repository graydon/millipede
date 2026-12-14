module

public import Millipede.Examples.WgNoise
public import Millipede.Examples.WgProto
public import Millipede.Lib.Args

/-!
# The root and the input of the WireGuard peer

The root of `wg` of `Examples/Wg.lean` and the functions that read its configuration, its random
bytes and the clock. The root keeps the keys as bytes. A variable has one label, so a root holding
a secret key would make the datagrams and counters secret too, and the step could not branch on
them; the handshake's functions take the keys as secret arguments instead.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args

/-- The number of transport messages `wg` sends. -/
public abbrev packets : Nat := 20

/-- The socket and the buffers of the datagrams. This is data. -/
public structure Net where
  /-- the socket's descriptor -/
  fd : UInt64
  /-- the peer's address, a `sockaddr_in` -/
  addr : Arr UInt8 16
  /-- the address of the sender of the last datagram -/
  src : Arr UInt8 16
  /-- the last datagram received -/
  datagram : Arr UInt8 256
  /-- the message being sent -/
  out : Arr UInt8 256
  deriving Data

/-- The keys the initiator keeps between steps, as bytes. This is data. -/
public structure Keys where
  /-- the static private key -/
  priv : Arr UInt8 32
  /-- the pre-shared key -/
  psk : Arr UInt8 32
  /-- the ephemeral private key -/
  eph : Arr UInt8 32
  /-- the chaining key after the initiation -/
  ck : Arr UInt8 32
  /-- the key of the transport messages sent -/
  send : Arr UInt8 32
  /-- the key of the transport messages received -/
  recv : Arr UInt8 32
  deriving Data

/-- How far the peer is through the protocol. This is data. -/
public structure Progress where
  /-- whether the initiation is sent -/
  initSent : Bool
  /-- whether a datagram of a response's type and length arrived after the initiation -/
  responded : Bool
  /-- whether a response held, so the transport keys are set -/
  ready : Bool
  /-- the number of transport messages sent, the counter of the next -/
  sent : UInt64
  /-- the least counter an echo may carry -/
  recvNext : UInt64
  /-- the number of echoes accepted -/
  echoed : UInt64
  /-- the number of datagrams refused -/
  rejected : UInt64
  deriving Data

/-- The root of `wg`. This is data. -/
public structure WgRoot where
  /-- the socket and its buffers -/
  net : Net
  /-- the progress through the protocol -/
  prog : Progress
  /-- the two static public keys -/
  statics : Statics
  /-- the keys, as bytes -/
  keys : Keys
  /-- the transcript hash after the initiation -/
  h : Arr UInt8 32
  /-- the initiator's index -/
  sender : UInt64
  /-- the responder's index -/
  receiver : UInt64
  /-- the packet of the last transport message sent -/
  pkt : Arr UInt8 48
  /-- the command line, then the configuration, the random bytes and the clock -/
  line : Arr UInt8 4096
  deriving Data

/-! ## Reading bytes -/

-- The little-endian number of the four bytes at `pos` of `d`.
mp def le32At (d : &Arr UInt8 256) (pos : usize) requires pos + 4 ≤ 256 : UInt64 :=
  d[pos].toUInt64 ||| (d[pos + 1].toUInt64 <<< 8) ||| (d[pos + 2].toUInt64 <<< 16) |||
    (d[pos + 3].toUInt64 <<< 24)

-- The little-endian number of the eight bytes at `pos` of `d`.
mp def le64At (d : &Arr UInt8 256) (pos : usize) requires pos + 8 ≤ 256 : UInt64 :=
  le32At (&d) pos ||| (le32At (&d) (pos + 4) <<< 32)

-- The TAI64N timestamp of the `timespec` `tsp`, its seconds and nanoseconds as little-endian
-- words: the seconds plus `2^62 + 10` in eight big-endian bytes, then the nanoseconds in four.
mp def tai64n (tsp : &Arr UInt8 16) (ts : &mut Arr UInt8 12) : Unit := do
  let secs := tsp[0].toUInt64 ||| (tsp[1].toUInt64 <<< 8) ||| (tsp[2].toUInt64 <<< 16) |||
    (tsp[3].toUInt64 <<< 24) ||| (tsp[4].toUInt64 <<< 32) ||| (tsp[5].toUInt64 <<< 40) |||
    (tsp[6].toUInt64 <<< 48) ||| (tsp[7].toUInt64 <<< 56)
  let nsec := tsp[8].toUInt64 ||| (tsp[9].toUInt64 <<< 8) ||| (tsp[10].toUInt64 <<< 16) |||
    (tsp[11].toUInt64 <<< 24)
  let t := secs +% 0x400000000000000a
  ts := #v[lowByte (t >>> 56), lowByte (t >>> 48), lowByte (t >>> 40), lowByte (t >>> 32),
    lowByte (t >>> 24), lowByte (t >>> 16), lowByte (t >>> 8), lowByte t, lowByte (nsec >>> 24),
    lowByte (nsec >>> 16), lowByte (nsec >>> 8), lowByte nsec]

/-! ## The configuration -/

-- Take the configuration from the first 98 bytes of `line` and clear them: the peer's address in
-- `net`, the public key of the peer in `st`, and the private and pre-shared keys in `keys`.
mp def loadConfig (line : &mut Arr UInt8 4096) (net : &mut Net) (st : &mut Statics)
    (keys : &mut Keys) : Unit := do
  net.addr := #v[2, 0, line[0], line[1], 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<32 do
    keys.priv[i] := line[2 + i]
    st.peer[i] := line[34 + i]
    keys.psk[i] := line[66 + i]
  for i in 0...<98 do
    line[i] := 0

/-- Reading a file neither sends nor receives a datagram. -/
theorem quiet_of_reads {t : List Event} (reads : Trace.Always ReadsFile t) : Trace.Always Quiet t :=
  fun e he => by rcases reads e he with h | h | h <;> simp [Quiet, h]

-- Read the configuration file named by the first argument into `line`: false when it cannot be
-- opened or is not 98 bytes. It neither sends nor receives a datagram, nor does any function here.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_of_reads in
mp def readConfig (line : &mut Arr UInt8 4096) ensures Trace.Always Quiet events : Bool := do
  let fd := openArg (&mut line) 1 0xFFFFFFFFFFFFFFFF
  if fd ≥ 0x8000000000000000 then
    return false
  let n := sysRead fd (&mut line[0...<99])
  let _ := sysClose fd
  return n == 98

-- Read 36 bytes from `/dev/urandom` into the ephemeral private key and the initiator's index:
-- false when they cannot be read.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def readRandom (line : &mut Arr UInt8 4096) (keys : &mut Keys) (sender : &mut UInt64)
    ensures Trace.Always Quiet events : Bool := do
  let path : Arr UInt8 12 := #v[47, 100, 101, 118, 47, 117, 114, 97, 110, 100, 111, 109]
  let fd := openPath (&path[0...<12]) 0 0
  if fd ≥ 0x8000000000000000 then
    return false
  let n := sysRead fd (&mut line[0...<36])
  let _ := sysClose fd
  if n != 36 then
    return false
  for i in 0...<32 do
    keys.eph[i] := line[i]
  sender := line[32].toUInt64 ||| (line[33].toUInt64 <<< 8) ||| (line[34].toUInt64 <<< 16) |||
    (line[35].toUInt64 <<< 24)
  for i in 0...<36 do
    line[i] := 0
  return true

/-! ## The packets and the report -/

-- The IPv4 packet of 48 bytes that transport message `c` carries, from 10.0.0.2 to 10.0.0.1, with
-- a payload that depends on `c`.
mp def makePacket (c : UInt64) (pkt : &mut Arr UInt8 48) : Unit := do
  pkt := #v[69, 0, 0, 48, 0, 0, 0, 0, 64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 20...<48 do
    pkt[i] := lowByte (c *% 7 +% i.toUInt64)

-- The decimal digits of `v`, at most 999, at `pos` of `buf`: the position after them.
mp def putNum (buf : &mut Arr UInt8 32) (pos : usize) (v : UInt64) requires pos + 3 ≤ 32
    ensures result ≤ pos + 3 : usize := do
  let n := if v > 999 then 999 else v
  if n ≥ 100 then
    buf[pos] := lowByte (48 +% n / 100)
    buf[pos + 1] := lowByte (48 +% n / 10 % 10)
    buf[pos + 2] := lowByte (48 +% n % 10)
    return pos + 3
  if n ≥ 10 then
    buf[pos] := lowByte (48 +% n / 10)
    buf[pos + 1] := lowByte (48 +% n % 10)
    return pos + 2
  buf[pos] := lowByte (48 +% n)
  return pos + 1

-- Print `wg: E echoed, R rejected` and exit with status 0.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def finish (prog : &Progress) ensures Trace.Always Quiet events : Unit := do
  let mut buf : Arr UInt8 32 := #v[119, 103, 58, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut cur := putNum (&mut buf) 4 prog.echoed
  let echoed : Arr UInt8 9 := #v[32, 101, 99, 104, 111, 101, 100, 44, 32]
  for i in 0...<9 do
    buf[cur + i] := echoed[i]
  cur := putNum (&mut buf) (cur + 9) prog.rejected
  let rejected : Arr UInt8 10 := #v[32, 114, 101, 106, 101, 99, 116, 101, 100, 10]
  for i in 0...<10 do
    buf[cur + i] := rejected[i]
  let _ := sysWrite 1 (&buf[0...<cur + 10])
  let _ := sysExit 0

end Millipede.Examples.Wg

mp unit
