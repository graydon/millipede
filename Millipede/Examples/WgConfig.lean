module

public import Millipede.Examples.WgNoise

/-!
# The configuration file of the WireGuard peer

`wg` of `Examples/Wg.lean` reads its configuration in the format that `wg setconf` reads, one
`[Interface]` section and one `[Peer]` section of `Key = value` lines:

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
```

Keys are matched without regard to case, a `#` starts a comment, and blank lines are skipped. A
key is 44 characters of base64. `Endpoint` is an IPv4 address and a port, and `AllowedIPs` a list
of IPv4 networks, separated by commas, which several lines may extend up to 16 networks; an IPv6
network is skipped. `PrivateKey`, `PublicKey` and `Endpoint` are required. Every other key, such as
those that `wg-quick` reads (`Address`, `DNS`, `MTU`, `Table`, `PreUp` and the like), is ignored,
so a `wg-quick` file loads too.

Six keys of `[Interface]` exist for tests. `MillipedeDeviceFd = N` makes the inherited descriptor
`N` the device in place of a TUN interface, and `MillipedeRekeyAfterMessages`,
`MillipedeRekeyAfterTime`, `MillipedeRekeyAttemptTime`, `MillipedeRekeyTimeout` and
`MillipedeKeepaliveTimeout` replace the protocol's limits, the times in milliseconds, so that a test
reaches them in seconds.

`parseConf` gives 0 when the file is well formed, the number of the first line that is not, or
`missingKey` when a required key is absent. Every function is safe on every input: the text is a
buffer of 4096 bytes, and each function reads only inside the bounds it is given.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- What `parseConf` gives when a required key is absent. -/
public abbrev missingKey : Nat := 0xFFFFFFFFFFFFFFFF

/-- What a parser of a number gives for text that is not one. -/
public abbrev notNumber : Nat := 0xFFFFFFFFFFFFFFFF

/-- The limits of a session that tests may change, each a number of messages or of milliseconds.
This is data. -/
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
  deriving Data

/-- The networks a peer may send from, IPv4 addresses and masks. This is data. -/
public structure Allowed where
  /-- the addresses of the networks -/
  addr : Arr UInt64 16
  /-- the masks of the networks -/
  mask : Arr UInt64 16
  /-- the number of networks -/
  count : UInt64
  deriving Data

/-- The scalar settings of the configuration. This is data. -/
public structure Opts where
  /-- the UDP port to listen on, or 0 for any -/
  listenPort : UInt64
  /-- the interval of persistent keepalives in milliseconds, or 0 for none -/
  persistentKeepalive : UInt64
  /-- the inherited descriptor of the device, or `2^64 - 1` for a TUN interface -/
  deviceFd : UInt64
  /-- the required keys seen: 1 for the private key, 2 for the peer's key, 4 for the endpoint -/
  seen : UInt64
  /-- the section being read: 0 before any, 1 in `[Interface]`, 2 in `[Peer]` -/
  part : UInt64
  deriving Data

/-- The configuration. This is data. -/
public structure Conf where
  /-- the interface's static private key -/
  priv : Arr UInt8 32
  /-- the peer's static public key -/
  peer : Arr UInt8 32
  /-- the pre-shared key, zero when none is given -/
  psk : Arr UInt8 32
  /-- the peer's address, a `sockaddr_in` -/
  endpoint : Arr UInt8 16
  /-- the networks the peer may send from -/
  allowed : Allowed
  /-- the limits of a session -/
  limits : Limits
  /-- the scalar settings -/
  opts : Opts
  deriving Data

/-! ## Spans of text -/

-- Whether `c` is a space, a tab or a carriage return.
mp def isBlank (c : UInt8) : Bool := c == 32 || c == 9 || c == 13

-- The position of the first byte `ch` in bytes `a` to `b` of `t`, or `b`.
mp def findByte (t : &Arr UInt8 4096) (a : usize) (b : usize) (ch : UInt8)
    requires a ≤ b ∧ b ≤ 4096 ensures a ≤ result ∧ result ≤ b : usize := do
  for k in 0...<min (b - a) 4096 invariant _ _ => ∀ r, result = some r → a ≤ r ∧ r ≤ b do
    if t[a + k] == ch then
      return a + k
  return b

-- The position of the first byte in bytes `a` to `b` of `t` that is not blank, or `b`.
mp def skipBlank (t : &Arr UInt8 4096) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ 4096 ensures a ≤ result ∧ result ≤ b : usize := do
  for k in 0...<min (b - a) 4096 invariant _ _ => ∀ r, result = some r → a ≤ r ∧ r ≤ b do
    if !isBlank t[a + k] then
      return a + k
  return b

-- The end of bytes `a` to `b` of `t` without the blanks that end them.
mp def trimEnd (t : &Arr UInt8 4096) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ 4096 ensures a ≤ result ∧ result ≤ b : usize := do
  let mut stop := b
  let mut done := false
  for _ in 0...<min (b - a) 4096 invariant _ _ => a ≤ stop' ∧ stop' ≤ b do
    if !done && stop > a then
      if isBlank t[stop - 1] then
        stop := stop - 1
      else
        done := true
  return stop

-- The ASCII letter `c` in lower case, and any other byte as it is.
mp def lower (c : UInt8) : UInt8 := if c ≥ 65 && c ≤ 90 then c + 32 else c

-- Whether bytes `a` to `b` of `t` are `name`, which is in lower case, in any case.
mp def spanIs (t : &Arr UInt8 4096) (a : usize) (b : usize) (name : &[UInt8])
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  if b - a != name.len then
    return false
  let mut same := true
  for i in 0...<min name.len 4096 do
    if a + i < b && lower t[a + i] != name[i] then
      same := false
  return same

/-! ## Values -/

-- The value of the base64 digit `c`, or 64 when it is not one.
mp def b64Val (c : UInt8) ensures result ≤ 64 : UInt64 := do
  if c ≥ 65 && c ≤ 90 then return c.toUInt64 - 65
  if c ≥ 97 && c ≤ 122 then return c.toUInt64 - 71
  if c ≥ 48 && c ≤ 57 then return c.toUInt64 + 4
  if c == 43 then return 62
  if c == 47 then return 63
  return 64

-- The 24 bits of the four base64 digits at `pos` of `t`, or a number of at least `2^24` when one
-- of them is not a digit.
mp def b64Quad (t : &Arr UInt8 4096) (pos : usize) requires pos + 4 ≤ 4096 : UInt64 := do
  let v0 := b64Val t[pos]
  let v1 := b64Val t[pos + 1]
  let v2 := b64Val t[pos + 2]
  let v3 := b64Val t[pos + 3]
  if v0 == 64 || v1 == 64 || v2 == 64 || v3 == 64 then
    return 0x1000000
  return (v0 <<< 18) ||| (v1 <<< 12) ||| (v2 <<< 6) ||| v3

-- Decode the key of 44 base64 characters, the last `=`, in bytes `a` to `b` of `t` into `out`:
-- false when they are not one.
mp def parseKey (t : &Arr UInt8 4096) (a : usize) (b : usize) (out : &mut Arr UInt8 32)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  if b - a != 44 then
    return false
  if t[a + 43] != 61 then
    return false
  let mut ok := true
  for g in 0...<10 do
    let w := b64Quad (&t) (a + 4 * g)
    if w ≥ 0x1000000 then
      ok := false
    out[3 * g] := lowByte (w >>> 16)
    out[3 * g + 1] := lowByte (w >>> 8)
    out[3 * g + 2] := lowByte w
  let v0 := b64Val t[a + 40]
  let v1 := b64Val t[a + 41]
  let v2 := b64Val t[a + 42]
  if v0 == 64 || v1 == 64 || v2 == 64 || v2 % 4 != 0 then
    return false
  let w := (v0 <<< 12) ||| (v1 <<< 6) ||| v2
  out[30] := lowByte (w >>> 10)
  out[31] := lowByte (w >>> 2)
  return ok

-- The decimal number in bytes `a` to `b` of `t` when it is at most `max`, below `2^60`, and
-- `notNumber` otherwise.
mp def parseNum (t : &Arr UInt8 4096) (a : usize) (b : usize) (max : UInt64)
    requires a ≤ b ∧ b ≤ 4096 ∧ max < 2 ^ 60 : UInt64 := do
  let mut v : UInt64 := 0
  let mut ok := a < b
  for k in 0...<min (b - a) 4096 do
    let c := t[a + k]
    if c < 48 || c > 57 || v > max then
      ok := false
    else
      v := v * 10 + (c - 48).toUInt64
  if !ok || v > max then
    return 0xFFFFFFFFFFFFFFFF
  return v

-- The IPv4 address written as four decimal numbers joined by dots in bytes `a` to `b` of `t`, or
-- `notNumber`.
mp def parseIp (t : &Arr UInt8 4096) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ 4096 : UInt64 := do
  let mut v : UInt64 := 0
  let mut octet : UInt64 := 0
  let mut digits : UInt64 := 0
  let mut dots : UInt64 := 0
  let mut ok := true
  for k in 0...<min (b - a) 4096 do
    let c := t[a + k]
    if c == 46 then
      if digits == 0 || dots ≥ 3 || octet > 255 then
        ok := false
      v := (v *% 256) +% octet
      octet := 0
      digits := 0
      dots := dots +% 1
    else if c ≥ 48 && c ≤ 57 && digits < 3 then
      octet := octet *% 10 +% (c - 48).toUInt64
      digits := digits + 1
    else
      ok := false
  if !ok || digits == 0 || dots != 3 || octet > 255 then
    return 0xFFFFFFFFFFFFFFFF
  return (v *% 256) +% octet

-- The `sockaddr_in` of the address and port `a.b.c.d:port` in bytes `a` to `b` of `t` into `out`:
-- false when they are not one.
mp def parseEndpoint (t : &Arr UInt8 4096) (a : usize) (b : usize) (out : &mut Arr UInt8 16)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  let colon := findByte (&t) a b 58
  if colon == b then
    return false
  let ip := parseIp (&t) a colon
  let port := parseNum (&t) (colon + 1) b 65535
  if ip > 0xFFFFFFFF || port == 0 || port > 65535 then
    return false
  out := #v[2, 0, lowByte (port >>> 8), lowByte port, lowByte (ip >>> 24), lowByte (ip >>> 16),
    lowByte (ip >>> 8), lowByte ip, 0, 0, 0, 0, 0, 0, 0, 0]
  return true

-- Add the IPv4 network `a.b.c.d/n` in bytes `a` to `b` of `t` to `allowed`, or skip it when it is
-- an IPv6 network: false when it is neither or `allowed` is full.
mp def parseNet (t : &Arr UInt8 4096) (a : usize) (b : usize) (allowed : &mut Allowed)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  if findByte (&t) a b 58 != b then
    return true
  let slash := findByte (&t) a b 47
  if slash == b || allowed.count ≥ 16 then
    return false
  let ip := parseIp (&t) a slash
  let bits := parseNum (&t) (slash + 1) b 32
  if ip > 0xFFFFFFFF || bits > 32 then
    return false
  let mask := if bits == 0 then 0 else (0xFFFFFFFF <<< (32 - bits)) &&& 0xFFFFFFFF
  allowed.addr[allowed.count.toUsize] := ip &&& mask
  allowed.mask[allowed.count.toUsize] := mask
  allowed.count := allowed.count + 1
  return true

-- Add the networks of the list in bytes `a` to `b` of `t`, separated by commas, to `allowed`:
-- false when one of them is not a network.
mp def parseNets (t : &Arr UInt8 4096) (a : usize) (b : usize) (allowed : &mut Allowed)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  let mut pos := a
  let mut ok := true
  for _ in 0...<17 invariant _ _ => a ≤ pos' ∧ pos' ≤ b do
    if ok && pos < b then
      let comma := findByte (&t) pos b 44
      let start := skipBlank (&t) pos comma
      let stop := trimEnd (&t) start comma
      if !parseNet (&t) start stop (&mut allowed) then
        ok := false
      pos := if comma < b then comma + 1 else b
  return ok && pos == b

/-! ## Lines -/

-- The code of the key of `[Interface]` in bytes `a` to `b` of `t`: 1 for `PrivateKey`, 2 for
-- `ListenPort`, 3 to 6 for `MillipedeRekeyAfterMessages`, `MillipedeRekeyAfterTime`,
-- `MillipedeRekeyAttemptTime` and `MillipedeRekeyTimeout`, 7 for `MillipedeDeviceFd`, 8 for
-- `MillipedeKeepaliveTimeout`, and 0 for any other.
mp def interfaceKey (t : &Arr UInt8 4096) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ 4096 : UInt64 := do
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
  return 0

-- The code of the key of `[Peer]` in bytes `a` to `b` of `t`: 1 for `PublicKey`, 2 for `PresharedKey`, 3 for
-- `Endpoint`, 4 for `AllowedIPs`, 5 for `PersistentKeepalive`, and 0 for any other.
mp def peerKey (t : &Arr UInt8 4096) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ 4096 : UInt64 := do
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

-- Take the value in bytes `a` to `b` of `t` of the key of `[Interface]` whose code is `key`:
-- false when it is not a value of that key.
mp def setInterface (t : &Arr UInt8 4096) (a : usize) (b : usize) (key : UInt64) (c : &mut Conf)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  if key == 1 then
    c.opts.seen := c.opts.seen ||| 1
    return parseKey (&t) a b (&mut c.priv)
  if key == 0 then
    return true
  let v := parseNum (&t) a b 0x0FFFFFFFFFFFFFFF
  if v == 0xFFFFFFFFFFFFFFFF then
    return false
  if key == 2 then
    if v > 65535 then
      return false
    c.opts.listenPort := v
  else if key == 3 then
    c.limits.rekeyAfterMessages := v
  else if key == 4 then
    c.limits.rekeyAfterTime := v
  else if key == 5 then
    c.limits.rekeyAttemptTime := v
  else if key == 6 then
    c.limits.rekeyTimeout := v
  else if key == 7 then
    if v < 3 then
      return false
    c.opts.deviceFd := v
  else
    c.limits.keepaliveTimeout := v
  return true

-- Take the value in bytes `a` to `b` of `t` of the key of `[Peer]` whose code is `key`: false
-- when it is not a value of that key.
mp def setPeer (t : &Arr UInt8 4096) (a : usize) (b : usize) (key : UInt64) (c : &mut Conf)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  if key == 1 then
    c.opts.seen := c.opts.seen ||| 2
    return parseKey (&t) a b (&mut c.peer)
  if key == 2 then
    return parseKey (&t) a b (&mut c.psk)
  if key == 3 then
    c.opts.seen := c.opts.seen ||| 4
    return parseEndpoint (&t) a b (&mut c.endpoint)
  if key == 4 then
    return parseNets (&t) a b (&mut c.allowed)
  if key == 5 then
    let off : Arr UInt8 3 := #v['o', 'f', 'f']
    if spanIs (&t) a b (&off[0...<3]) then
      c.opts.persistentKeepalive := 0
      return true
    let v := parseNum (&t) a b 65535
    if v > 65535 then
      return false
    c.opts.persistentKeepalive := v * 1000
  return true

-- Take the section header in bytes `a` to `b` of `t`: false when it is neither `[Interface]` nor
-- the first `[Peer]`.
mp def setSection (t : &Arr UInt8 4096) (a : usize) (b : usize) (c : &mut Conf)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
  let interface : Arr UInt8 11 := #v['[', 'i', 'n', 't', 'e', 'r', 'f', 'a', 'c', 'e', ']']
  if spanIs (&t) a b (&interface[0...<11]) then
    c.opts.part := 1
    return true
  let peer : Arr UInt8 6 := #v['[', 'p', 'e', 'e', 'r', ']']
  if spanIs (&t) a b (&peer[0...<6]) && c.opts.part != 2 && c.opts.seen &&& 2 == 0 then
    c.opts.part := 2
    return true
  return false

-- Take the line in bytes `a` to `b` of `t`, without its newline: false when it is malformed.
mp def parseLine (t : &Arr UInt8 4096) (a : usize) (b : usize) (c : &mut Conf)
    requires a ≤ b ∧ b ≤ 4096 : Bool := do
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
    let key := interfaceKey (&t) start keyEnd
    return setInterface (&t) valStart stop key (&mut c)
  if c.opts.part == 2 then
    let key := peerKey (&t) start keyEnd
    return setPeer (&t) valStart stop key (&mut c)
  return false

-- Start a configuration with no keys, no networks and the protocol's limits.
mp def startConf (c : &mut Conf) : Unit := do
  c.limits := ⟨0x1000000000000000, 120000, 90000, 5000, 10000⟩
  c.opts := ⟨0, 0, 0xFFFFFFFFFFFFFFFF, 0, 0⟩
  c.allowed.count := 0
  for i in 0...<32 do
    c.psk[i] := 0

-- Read the configuration in the first `len` bytes of `t` into `c`: 0, the number of the first
-- malformed line, or `missingKey`.
mp def parseConf (t : &Arr UInt8 4096) (len : usize) (c : &mut Conf) requires len ≤ 4096 :
    UInt64 := do
  startConf (&mut c)
  let mut pos : usize := 0
  let mut line : UInt64 := 0
  let mut bad : UInt64 := 0
  for _ in 0...<4096 invariant _ _ => pos' ≤ len do
    if bad == 0 && pos < len then
      let stop := findByte (&t) pos len 10
      line := line +% 1
      if !parseLine (&t) pos stop (&mut c) then
        bad := line
      pos := if stop < len then stop + 1 else len
  if bad != 0 then
    return bad
  if c.opts.seen != 7 then
    return 0xFFFFFFFFFFFFFFFF
  return 0

end Millipede.Examples.Wg

mp unit
