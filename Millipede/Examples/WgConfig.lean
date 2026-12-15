module

public import Millipede.Examples.WgText

/-!
# The configuration file of the WireGuard peer

`wg` of `Examples/Wg.lean` reads its configuration in the format that `wg setconf` reads, one
`[Interface]` section and up to `maxPeers` sections `[Peer]` of `Key = value` lines:

```
[Interface]
PrivateKey = yAnz5TF+lXXJte14tji3zlMNq+hd2rYUIgJBgB3fBmk=
ListenPort = 51820

[Peer]
PublicKey = xTIBA5rboUvnH4htodjb6e697QjLERt1NAB4mZqp8Dg=
PresharedKey = /UwcSPg38hW/D9Y3tcS1FOV0K1wuURMbS0sesJEP5ak=
Endpoint = 192.0.2.1:51820
AllowedIPs = 10.66.0.0/24, 10.66.1.1/32
PersistentKeepalive = 25

[Peer]
PublicKey = TrMvSoP4jYQlY6RIzBgbssQqY3vxI2Pi+y71lOWWXX0=
AllowedIPs = 10.66.2.0/24, fd00:66::/64
```

Keys are matched without regard to case, a `#` starts a comment, and blank lines are skipped. A
key is 44 characters of base64. `PrivateKey` is required, and so is each peer's `PublicKey`.
`Endpoint` is an IPv4 address and a port, and a peer without one is reached only once it has sent
from an address. `AllowedIPs` is a list of IPv4 and IPv6 networks separated by commas, which
several lines may extend, and a network without a prefix's length is one address. Every network of
every peer goes into one routing table of `maxRoutes` entries, `Conf.routes`, under the slot of its
peer, the peers being numbered from 0 in the order of the file. `PersistentKeepalive` is a number
of seconds or `off`. Every other key, such as those that `wg-quick` reads (`Address`, `DNS`, `MTU`,
`Table`, `PreUp` and the like), is ignored, so a `wg-quick` file loads too.

Seven keys of `[Interface]` exist for tests. `MillipedeDeviceFd = N` makes the inherited descriptor
`N` the device in place of a TUN interface, and `MillipedeRekeyAfterMessages`,
`MillipedeRekeyAfterTime`, `MillipedeRekeyAttemptTime`, `MillipedeRekeyTimeout` and
`MillipedeKeepaliveTimeout` replace the protocol's limits, the times in milliseconds, so that a test
reaches them in seconds. `MillipedeLoadLimit` is the number of initiations a second above which the
peer, as responder, requires the second MAC and answers without it with a cookie, 64 unless it is
given, and 0 makes every initiation need one.

`parseConf` gives 0 when the file is well formed, the number of the first line that is not, or
`missingKey` when the private key, every peer or a peer's public key is absent. A line is malformed
when it is not a section, a comment or `Key = value`, when a value is not one of its key, when an
endpoint is an IPv6 address, since the peer sends over IPv4 only, when the routing table is full,
and when it opens a seventeenth peer. Every function is safe on every input: the text is a buffer
of `textSize` bytes, and each function reads only inside the bounds it is given.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- What `parseConf` gives when a required key is absent. -/
public abbrev missingKey : Nat := 0xFFFFFFFFFFFFFFFF

/-- The most peers a configuration has. -/
public abbrev maxPeers : Nat := 16

/-- The limits of a session that tests may change, each a number of messages, of milliseconds or
of initiations a second. This is data. -/
public structure Limits where
  /-- the transport messages sent under a session's keys after which a new handshake starts -/
  rekeyAfterMessages : UInt64
  /-- the age of a session after which a new handshake starts -/
  rekeyAfterTime : UInt64
  /-- how long a handshake is retried before it is given up -/
  rekeyAttemptTime : UInt64
  /-- how long an initiation waits for its response before it is sent again -/
  rekeyTimeout : UInt64
  /-- how long after a transport message arrives an empty one answers it, if nothing else is sent -/
  keepaliveTimeout : UInt64
  /-- the initiations a second above which the responder requires a cookie -/
  loadLimit : UInt64
  deriving Data

/-- The scalar settings of the configuration and the state of its reading. This is data. -/
public structure Opts where
  /-- the UDP port to listen on, or 0 for any -/
  listenPort : UInt64
  /-- the inherited descriptor of the device, or `2^64 - 1` for a TUN interface -/
  deviceFd : UInt64
  /-- bit 1 when `PrivateKey` was given, bit 2 when a peer lacked its `PublicKey` -/
  seen : UInt64
  /-- the section being read: 0 before any, 1 in `[Interface]`, 2 in `[Peer]` -/
  part : UInt64
  /-- the number of `[Peer]` sections so far -/
  peers : UInt64
  /-- 1 when the peer being read has its `PublicKey`, and 0 before -/
  peerSeen : UInt64
  deriving Data

/-- What the configuration says of a peer. This is data. -/
public structure PeerConf where
  /-- the interface's static public key, which the setup fills in, and the peer's -/
  statics : Statics
  /-- the pre-shared key, zero when none is given -/
  psk : Arr UInt8 32
  /-- the peer's address, a `sockaddr_in`, or zero bytes when none is given -/
  endpoint : Arr UInt8 16
  /-- the interval of persistent keepalives in milliseconds, or 0 for none -/
  keepalive : UInt64
  deriving Data

/-- The configuration. This is data. -/
public structure Conf where
  /-- the interface's static private key -/
  priv : Arr UInt8 32
  /-- the peers, the first `opts.peers` of them in use -/
  peers : Arr PeerConf 16
  /-- the networks of every peer -/
  routes : Routes
  /-- the limits of a session -/
  limits : Limits
  /-- the scalar settings -/
  opts : Opts
  deriving Data

/-! ## Keys -/

-- The code of the key of `[Interface]` in bytes `a` to `b` of `t`: 1 for `PrivateKey`, 2 for
-- `ListenPort`, 3 to 6 for `MillipedeRekeyAfterMessages`, `MillipedeRekeyAfterTime`,
-- `MillipedeRekeyAttemptTime` and `MillipedeRekeyTimeout`, 7 for `MillipedeDeviceFd`, 8 for
-- `MillipedeKeepaliveTimeout`, 9 for `MillipedeLoadLimit`, and 0 for any other.
mp def interfaceKey (t : &Arr UInt8 textSize) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ textSize : UInt64 := do
  let privateKey : Arr UInt8 10 := #v['p', 'r', 'i', 'v', 'a', 't', 'e', 'k', 'e', 'y']
  if spanIs (&t) a b (&privateKey[0...<10]) then return 1
  let listenPort : Arr UInt8 10 := #v['l', 'i', 's', 't', 'e', 'n', 'p', 'o', 'r', 't']
  if spanIs (&t) a b (&listenPort[0...<10]) then return 2
  let afterMessages : Arr UInt8 27 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'r', 'e',
    'k', 'e', 'y', 'a', 'f', 't', 'e', 'r', 'm', 'e', 's', 's', 'a', 'g', 'e', 's']
  if spanIs (&t) a b (&afterMessages[0...<27]) then return 3
  let afterTime : Arr UInt8 23 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'r', 'e', 'k',
    'e', 'y', 'a', 'f', 't', 'e', 'r', 't', 'i', 'm', 'e']
  if spanIs (&t) a b (&afterTime[0...<23]) then return 4
  let attemptTime : Arr UInt8 25 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'r', 'e',
    'k', 'e', 'y', 'a', 't', 't', 'e', 'm', 'p', 't', 't', 'i', 'm', 'e']
  if spanIs (&t) a b (&attemptTime[0...<25]) then return 5
  let timeout : Arr UInt8 21 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'r', 'e', 'k',
    'e', 'y', 't', 'i', 'm', 'e', 'o', 'u', 't']
  if spanIs (&t) a b (&timeout[0...<21]) then return 6
  let deviceFd : Arr UInt8 17 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'd', 'e', 'v',
    'i', 'c', 'e', 'f', 'd']
  if spanIs (&t) a b (&deviceFd[0...<17]) then return 7
  let keepalive : Arr UInt8 25 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'k', 'e', 'e',
    'p', 'a', 'l', 'i', 'v', 'e', 't', 'i', 'm', 'e', 'o', 'u', 't']
  if spanIs (&t) a b (&keepalive[0...<25]) then return 8
  let loadLimit : Arr UInt8 18 := #v['m', 'i', 'l', 'l', 'i', 'p', 'e', 'd', 'e', 'l', 'o', 'a',
    'd', 'l', 'i', 'm', 'i', 't']
  if spanIs (&t) a b (&loadLimit[0...<18]) then return 9
  return 0

-- The code of the key of `[Peer]` in bytes `a` to `b` of `t`: 1 for `PublicKey`, 2 for
-- `PresharedKey`, 3 for `Endpoint`, 4 for `AllowedIPs`, 5 for `PersistentKeepalive`, and 0 for any
-- other.
mp def peerKey (t : &Arr UInt8 textSize) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ textSize : UInt64 := do
  let publicKey : Arr UInt8 9 := #v['p', 'u', 'b', 'l', 'i', 'c', 'k', 'e', 'y']
  if spanIs (&t) a b (&publicKey[0...<9]) then return 1
  let presharedKey : Arr UInt8 12 := #v['p', 'r', 'e', 's', 'h', 'a', 'r', 'e', 'd', 'k', 'e',
    'y']
  if spanIs (&t) a b (&presharedKey[0...<12]) then return 2
  let endpoint : Arr UInt8 8 := #v['e', 'n', 'd', 'p', 'o', 'i', 'n', 't']
  if spanIs (&t) a b (&endpoint[0...<8]) then return 3
  let allowedIps : Arr UInt8 10 := #v['a', 'l', 'l', 'o', 'w', 'e', 'd', 'i', 'p', 's']
  if spanIs (&t) a b (&allowedIps[0...<10]) then return 4
  let keepalive : Arr UInt8 19 := #v['p', 'e', 'r', 's', 'i', 's', 't', 'e', 'n', 't', 'k', 'e',
    'e', 'p', 'a', 'l', 'i', 'v', 'e']
  if spanIs (&t) a b (&keepalive[0...<19]) then return 5
  return 0

/-! ## Values -/

-- Take the number `v` as the limit of `limits` whose key of `[Interface]` has the code `key`, one
-- of 3, 4, 5, 6, 8 and 9.
mp def setLimit (limits : &mut Limits) (key : UInt64) (v : UInt64) : Unit := do
  if key == 3 then
    limits.rekeyAfterMessages := v
  else if key == 4 then
    limits.rekeyAfterTime := v
  else if key == 5 then
    limits.rekeyAttemptTime := v
  else if key == 6 then
    limits.rekeyTimeout := v
  else if key == 8 then
    limits.keepaliveTimeout := v
  else
    limits.loadLimit := v

-- Take the value in bytes `a` to `b` of `t` of the key of `[Interface]` whose code is `key` into
-- the private key `priv`, the limits or the settings: false when it is not a value of that key.
mp def setInterface (t : &Arr UInt8 textSize) (a : usize) (b : usize) (key : UInt64)
    (priv : &mut Arr UInt8 32) (limits : &mut Limits) (opts : &mut Opts)
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  if key == 1 then
    opts.seen := opts.seen ||| 1
    return parseKey (&t) a b (&mut priv)
  if key == 0 then
    return true
  let v := parseNum (&t) a b 0x0FFFFFFFFFFFFFFF
  if v == 0xFFFFFFFFFFFFFFFF || key == 2 && v > 65535 || key == 7 && v < 3 then
    return false
  if key == 2 then
    opts.listenPort := v
  else if key == 7 then
    opts.deviceFd := v
  else
    setLimit (&mut limits) key v
  return true

-- Add the network `address/bits`, or the single address, in bytes `a` to `b` of `t` to `routes`
-- for the peer in slot `slot`: false when it is not a network or the table is full.
mp def parseNet (t : &Arr UInt8 textSize) (a : usize) (b : usize) (routes : &mut Routes)
    (slot : UInt64) requires a ≤ b ∧ b ≤ textSize : Bool := do
  let slash := findByte (&t) a b 47
  let v6 := findByte (&t) a slash 58 != slash
  let mut bits : UInt64 := if v6 then 128 else 32
  if slash != b then
    bits := parseNum (&t) (slash + 1) b bits
    if bits == 0xFFFFFFFFFFFFFFFF then
      return false
  if v6 then
    let mut k : Key := ⟨true, 0, 0⟩
    if !parseIp6 (&t) a slash (&mut k) then
      return false
    return addRoute (&mut routes) true k.hi k.lo bits slot
  let ip := parseIp (&t) a slash
  if ip > 0xFFFFFFFF then
    return false
  return addRoute (&mut routes) false 0 ip bits slot

-- Add the networks of the list in bytes `a` to `b` of `t`, separated by commas, to `routes` for
-- the peer in slot `slot`: false when one of them is not a network or the table is full.
mp def parseNets (t : &Arr UInt8 textSize) (a : usize) (b : usize) (routes : &mut Routes)
    (slot : UInt64) requires a ≤ b ∧ b ≤ textSize : Bool := do
  let mut pos := a
  let mut ok := true
  for _ in 0...<65 invariant _ _ => a ≤ pos' ∧ pos' ≤ b do
    if ok && pos < b then
      let comma := findByte (&t) pos b 44
      let start := skipBlank (&t) pos comma
      let stop := trimEnd (&t) start comma
      if !parseNet (&t) start stop (&mut routes) slot then
        ok := false
      pos := if comma < b then comma + 1 else b
  return ok && pos == b

-- Take the value in bytes `a` to `b` of `t` of the key of `[Peer]` whose code is `key`, other than
-- `AllowedIPs`, into the peer `pc`: false when it is not a value of that key.
mp def setPeer (t : &Arr UInt8 textSize) (a : usize) (b : usize) (key : UInt64)
    (pc : &mut PeerConf) requires a ≤ b ∧ b ≤ textSize : Bool := do
  if key == 1 then
    return parseKey (&t) a b (&mut pc.statics.peer)
  if key == 2 then
    return parseKey (&t) a b (&mut pc.psk)
  if key == 3 then
    return parseEndpoint (&t) a b (&mut pc.endpoint)
  if key == 5 then
    let off : Arr UInt8 3 := #v['o', 'f', 'f']
    if spanIs (&t) a b (&off[0...<3]) then
      pc.keepalive := 0
      return true
    let v := parseNum (&t) a b 65535
    if v > 65535 then
      return false
    pc.keepalive := v * 1000
  return true

/-! ## Sections and lines -/

-- Note in `opts` a peer whose section ends without its public key.
mp def notePeerEnd (opts : &mut Opts) : Unit := do
  if opts.part == 2 && opts.peerSeen == 0 then
    opts.seen := opts.seen ||| 2

-- Start the peer `pc` with no pre-shared key, no endpoint and no persistent keepalive.
mp def resetPeer (pc : &mut PeerConf) : Unit := do
  pc.psk := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
  pc.endpoint := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  pc.keepalive := 0

-- Take the section header in bytes `a` to `b` of `t`: false when it is neither `[Interface]` nor
-- `[Peer]`, or when it opens a peer past `maxPeers`.
mp def setSection (t : &Arr UInt8 textSize) (a : usize) (b : usize) (c : &mut Conf)
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  let interface : Arr UInt8 11 := #v['[', 'i', 'n', 't', 'e', 'r', 'f', 'a', 'c', 'e', ']']
  if spanIs (&t) a b (&interface[0...<11]) then
    notePeerEnd (&mut c.opts)
    c.opts.part := 1
    return true
  let peer : Arr UInt8 6 := #v['[', 'p', 'e', 'e', 'r', ']']
  let n := c.opts.peers
  if !spanIs (&t) a b (&peer[0...<6]) || n ≥ 16 then
    return false
  notePeerEnd (&mut c.opts)
  let k := n.toUsize
  resetPeer (&mut c.peers[k])
  c.opts.peers := n + 1
  c.opts.part := 2
  c.opts.peerSeen := 0
  return true

-- Take the `Key = value` line of `[Interface]` whose key is in bytes `start` to `keyEnd` and value
-- in bytes `valStart` to `stop` of `t`: false when it is malformed.
mp def setInterfaceKey (t : &Arr UInt8 textSize) (start : usize) (keyEnd : usize)
    (valStart : usize) (stop : usize) (c : &mut Conf)
    requires start ≤ keyEnd ∧ valStart ≤ stop ∧ keyEnd ≤ textSize ∧ stop ≤ textSize : Bool := do
  let key := interfaceKey (&t) start keyEnd
  return setInterface (&t) valStart stop key (&mut c.priv) (&mut c.limits) (&mut c.opts)

-- Take the `Key = value` line of the latest `[Peer]` whose key is in bytes `start` to `keyEnd` and
-- value in bytes `valStart` to `stop` of `t`: false when it is malformed.
mp def setPeerKey (t : &Arr UInt8 textSize) (start : usize) (keyEnd : usize) (valStart : usize)
    (stop : usize) (c : &mut Conf)
    requires start ≤ keyEnd ∧ valStart ≤ stop ∧ keyEnd ≤ textSize ∧ stop ≤ textSize : Bool := do
  if c.opts.peers == 0 || c.opts.peers > 16 then
    return false
  let slot := c.opts.peers - 1
  let key := peerKey (&t) start keyEnd
  if key == 4 then
    return parseNets (&t) valStart stop (&mut c.routes) slot
  if key == 1 then
    c.opts.peerSeen := 1
  let k := slot.toUsize
  let mut pc : PeerConf := c.peers[k]
  let ok := setPeer (&t) valStart stop key (&mut pc)
  c.peers[k] := pc
  return ok

-- Take the line in bytes `a` to `b` of `t`, without its newline: false when it is malformed.
mp def parseLine (t : &Arr UInt8 textSize) (a : usize) (b : usize) (c : &mut Conf)
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  let hash := findByte (&t) a b 35
  let start := skipBlank (&t) a hash
  let stop := trimEnd (&t) start hash
  if start == stop then
    return true
  if t[start] == 91 then
    return setSection (&t) start stop (&mut c)
  let eq := findByte (&t) start stop 61
  if eq == stop then
    return false
  let keyEnd := trimEnd (&t) start eq
  let valStart := skipBlank (&t) (eq + 1) stop
  if c.opts.part == 1 then
    return setInterfaceKey (&t) start keyEnd valStart stop (&mut c)
  if c.opts.part == 2 then
    return setPeerKey (&t) start keyEnd valStart stop (&mut c)
  return false

-- Start a configuration with no keys, no peers, no networks and the protocol's limits.
mp def startConf (c : &mut Conf) : Unit := do
  c.limits := ⟨0x1000000000000000, 120000, 90000, 5000, 10000, 64⟩
  c.opts := ⟨0, 0xFFFFFFFFFFFFFFFF, 0, 0, 0, 0⟩
  c.routes.count := 0

-- Read the configuration in the first `len` bytes of `t` into `c`: 0, the number of the first
-- malformed line, or `missingKey`.
mp def parseConf (t : &Arr UInt8 textSize) (len : usize) (c : &mut Conf) requires len ≤ textSize :
    UInt64 := do
  startConf (&mut c)
  let mut pos : usize := 0
  let mut line : UInt64 := 0
  let mut bad : UInt64 := 0
  for _ in 0...<textSize invariant _ _ => pos' ≤ len do
    if bad == 0 && pos < len then
      let stop := findByte (&t) pos len 10
      line := line +% 1
      if !parseLine (&t) pos stop (&mut c) then
        bad := line
      pos := if stop < len then stop + 1 else len
  if bad != 0 then
    return bad
  notePeerEnd (&mut c.opts)
  if c.opts.seen != 1 || c.opts.peers == 0 then
    return 0xFFFFFFFFFFFFFFFF
  return 0

end Millipede.Examples.Wg

mp unit
