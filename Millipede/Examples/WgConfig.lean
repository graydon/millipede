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

`parseConf` reads the text as a slice, and each line, key and value through a cursor over it. It
gives `ok ()` when the file is well formed, `err (.badLine n)` when its line `n` is not, and
`err .missingKey` when the private key, every peer or a peer's public key is absent. A line is
malformed when it is not a section, a comment or `Key = value`, when a value is not one of its key,
when an endpoint is an IPv6 address, since the peer sends over IPv4 only, when the routing table is
full, and when it opens a seventeenth peer. Every function is safe on every input, because slices
and cursors carry their bounds, and a function that writes a part of the configuration only when
it succeeds is atomic.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The most peers a configuration has. -/
public abbrev maxPeers : Nat := 16

/-- The transport messages after which a new handshake starts, `2^60` as the WireGuard paper sets.
-/
public abbrev rekeyAfterMessages : UInt64 := 0x1000000000000000

/-- The age of a session in milliseconds after which a new handshake starts. -/
public abbrev rekeyAfterTime : UInt64 := 120000

/-- How long in milliseconds a handshake is retried before it is given up. -/
public abbrev rekeyAttemptTime : UInt64 := 90000

/-- How long in milliseconds an initiation waits for its response before it is sent again. -/
public abbrev rekeyTimeout : UInt64 := 5000

/-- How long in milliseconds after a transport message arrives an empty one answers it. -/
public abbrev keepaliveTimeout : UInt64 := 10000

/-- The initiations a second above which the responder requires a cookie. -/
public abbrev loadLimit : UInt64 := 64

/-- The largest interval of persistent keepalives in seconds, which `wg` keeps in 16 bits. -/
public abbrev keepaliveMax : UInt64 := 65535

/-- The bits of an IPv4 address, the longest prefix of an IPv4 network. -/
public abbrev ip4Bits : UInt64 := 32

/-- The bits of an IPv6 address, the longest prefix of an IPv6 network. -/
public abbrev ip6Bits : UInt64 := 128

/-- The milliseconds of a second. -/
public abbrev msPerSecond : UInt64 := 1000

/-- The lowest descriptor that `MillipedeDeviceFd` may name, the first after standard input,
output and error. -/
public abbrev firstFd : UInt64 := 3

/-- What `deviceFd` holds when the device is a TUN interface. -/
public abbrev noFd : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- The bit of `Opts.seen` set when `PrivateKey` is given. -/
public abbrev sawPrivateKey : UInt64 := 1

/-- The bit of `Opts.seen` set when a peer's section ends without its `PublicKey`. -/
public abbrev sawKeylessPeer : UInt64 := 2

/-- Why `parseConf` refuses a configuration. This is data. -/
public inductive ConfError where
  /-- the line of this number, counted from 1, is malformed -/
  | badLine (line : UInt64)
  /-- the private key, every peer or a peer's public key is absent -/
  | missingKey
  deriving Data

/-- What `Opts.part` holds before any section. -/
public abbrev beforeSections : UInt64 := 0

/-- What `Opts.part` holds in `[Interface]`. -/
public abbrev inInterface : UInt64 := 1

/-- What `Opts.part` holds in a `[Peer]`. -/
public abbrev inPeer : UInt64 := 2

/-- The keys of `[Interface]` that the parser reads. This is data. -/
public inductive InterfaceKey where
  /-- `PrivateKey` -/
  | privateKey
  /-- `ListenPort` -/
  | listenPort
  /-- `MillipedeRekeyAfterMessages` -/
  | rekeyAfterMessages
  /-- `MillipedeRekeyAfterTime` -/
  | rekeyAfterTime
  /-- `MillipedeRekeyAttemptTime` -/
  | rekeyAttemptTime
  /-- `MillipedeRekeyTimeout` -/
  | rekeyTimeout
  /-- `MillipedeDeviceFd` -/
  | deviceFd
  /-- `MillipedeKeepaliveTimeout` -/
  | keepaliveTimeout
  /-- `MillipedeLoadLimit` -/
  | loadLimit
  /-- any other key, which is ignored -/
  | other
  deriving Data

/-- The keys of `[Peer]` that the parser reads. This is data. -/
public inductive PeerKey where
  /-- `PublicKey` -/
  | publicKey
  /-- `PresharedKey` -/
  | presharedKey
  /-- `Endpoint` -/
  | endpoint
  /-- `AllowedIPs` -/
  | allowedIps
  /-- `PersistentKeepalive` -/
  | persistentKeepalive
  /-- any other key, which is ignored -/
  | other
  deriving Data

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
  /-- the inherited descriptor of the device, or `noFd` for a TUN interface -/
  deviceFd : UInt64
  /-- the bit `sawPrivateKey` when `PrivateKey` was given, and `sawKeylessPeer` when a peer lacked
  its `PublicKey` -/
  seen : UInt64
  /-- the section being read, `beforeSections`, `inInterface` or `inPeer`; a word rather than an
  enum, because the automation does not prove `safe` of a function that lends a record holding an
  enum field to a callee -/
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

-- The key of `[Interface]` that `name` is, in any case.
mp def interfaceKey (name : &[UInt8]) : InterfaceKey := do
  if spanIs name (&"privatekey") then return .privateKey
  if spanIs name (&"listenport") then return .listenPort
  if spanIs name (&"millipederekeyaftermessages") then return .rekeyAfterMessages
  if spanIs name (&"millipederekeyaftertime") then return .rekeyAfterTime
  if spanIs name (&"millipederekeyattempttime") then return .rekeyAttemptTime
  if spanIs name (&"millipederekeytimeout") then return .rekeyTimeout
  if spanIs name (&"millipededevicefd") then return .deviceFd
  if spanIs name (&"millipedekeepalivetimeout") then return .keepaliveTimeout
  if spanIs name (&"millipedeloadlimit") then return .loadLimit
  return .other

-- The key of `[Peer]` that `name` is, in any case.
mp def peerKey (name : &[UInt8]) : PeerKey := do
  if spanIs name (&"publickey") then return .publicKey
  if spanIs name (&"presharedkey") then return .presharedKey
  if spanIs name (&"endpoint") then return .endpoint
  if spanIs name (&"allowedips") then return .allowedIps
  if spanIs name (&"persistentkeepalive") then return .persistentKeepalive
  return .other

/-! ## Values -/

-- Take the UDP port in `s` into `opts`.
mp def atomic setListenPort (s : &[UInt8]) (opts : &mut Opts) : Result Unit Unit := do
  match parseNum s portMax with
  | ok v =>
    opts.listenPort := v
    return ok ()
  | err _ => return err ()

-- Take the inherited descriptor in `s`, at least `firstFd`, into `opts`.
mp def atomic setDeviceFd (s : &[UInt8]) (opts : &mut Opts) : Result Unit Unit := do
  match parseNum s numberMax with
  | ok v =>
    if v < firstFd then
      return err ()
    opts.deviceFd := v
    return ok ()
  | err _ => return err ()

-- Take the private key in `s` into `priv`, and note in `opts` that it was given.
mp def atomic setPrivateKey (s : &[UInt8]) (priv : &mut Arr UInt8 32) (opts : &mut Opts) :
    Result Unit Unit := do
  match parseKey s (&mut priv) with
  | ok _ =>
    opts.seen := opts.seen ||| sawPrivateKey
    return ok ()
  | err _ => return err ()

-- Set the limit of `limits` that the key `key` of `[Interface]` names to `v`.
mp def putLimit (key : InterfaceKey) (v : UInt64) (limits : &mut Limits) : Unit := do
  match key with
  | .rekeyAfterMessages => limits.rekeyAfterMessages := v
  | .rekeyAfterTime => limits.rekeyAfterTime := v
  | .rekeyAttemptTime => limits.rekeyAttemptTime := v
  | .rekeyTimeout => limits.rekeyTimeout := v
  | .keepaliveTimeout => limits.keepaliveTimeout := v
  | _ => limits.loadLimit := v

-- Take the number in `s` as the limit of `limits` that the key `key` of `[Interface]` names.
mp def atomic setLimit (key : InterfaceKey) (s : &[UInt8]) (limits : &mut Limits) :
    Result Unit Unit := do
  match parseNum s numberMax with
  | ok v =>
    putLimit key v (&mut limits)
    return ok ()
  | err _ => return err ()

-- Take the value in `s` of the key `key` of `[Interface]` into the private key `priv`, the limits
-- or the settings.
mp def atomic setInterface (key : InterfaceKey) (s : &[UInt8]) (priv : &mut Arr UInt8 32)
    (limits : &mut Limits) (opts : &mut Opts) : Result Unit Unit := do
  match key with
  | .privateKey => return setPrivateKey s (&mut priv) (&mut opts)
  | .listenPort => return setListenPort s (&mut opts)
  | .deviceFd => return setDeviceFd s (&mut opts)
  | .other => return ok ()
  | _ => return setLimit key s (&mut limits)

-- Add the network of the IPv4 or IPv6 address in `s` and the prefix of `bits` bits to `routes` for
-- the peer in slot `slot`.
mp def addNet (s : &[UInt8]) (v6 : Bool) (bits : UInt64) (routes : &mut Routes) (slot : UInt64) :
    Result Unit Unit := do
  if v6 then
    let mut k : Key := ⟨true, 0, 0⟩
    match parseIp6 s (&mut k) with
    | ok _ =>
      if addRoute (&mut routes) true k.hi k.lo bits slot then
        return ok ()
      return err ()
    | err _ => return err ()
  match parseIp s with
  | ok ip =>
    if addRoute (&mut routes) false 0 ip bits slot then
      return ok ()
    return err ()
  | err _ => return err ()

-- Add the network `address/bits`, or the single address, in `s` to `routes` for the peer in slot
-- `slot`.
mp def parseNet (s : &[UInt8]) (routes : &mut Routes) (slot : UInt64) : Result Unit Unit := do
  let mut slash := s.cursor
  skipTo (&mut slash) '/'
  let mut addr := s.cursor
  addr.dropBack slash.len
  let text := addr.rest
  let mut colon := text.cursor
  skipTo (&mut colon) ':'
  let v6 := colon.len != 0
  let full : UInt64 := if v6 then ip6Bits else ip4Bits
  if slash.len == 0 then
    return addNet text v6 full (&mut routes) slot
  slash.advance 1
  match parseNum slash.rest full with
  | ok bits => return addNet text v6 bits (&mut routes) slot
  | err _ => return err ()

-- Add the network at the front of the list `rest`, up to its first comma, to `routes` for the peer
-- in slot `slot`, and consume it and the comma.
mp def takeNet (rest : &mut Cursor UInt8) (routes : &mut Routes) (slot : UInt64) :
    Result Unit Unit := do
  let text := rest.rest
  skipTo (&mut rest) ','
  let mut net := text.cursor
  net.dropBack rest.len
  trim (&mut net)
  if rest.len != 0 then
    rest.advance 1
  return parseNet net.rest (&mut routes) slot

-- Add the networks of the list in `s`, separated by commas, to `routes` for the peer in slot
-- `slot`. A list holds at most one more item than the table has entries, since the last fills it.
mp def parseNets (s : &[UInt8]) (routes : &mut Routes) (slot : UInt64) : Result Unit Unit := do
  let mut rest := s.cursor
  for _ in 0...<maxRoutes + 1 do
    if rest.len == 0 then
      break
    match takeNet (&mut rest) (&mut routes) slot with
    | ok _ => continue
    | err _ => return err ()
  if rest.len != 0 then
    return err ()
  return ok ()

-- Take the interval of persistent keepalives in `s`, a number of seconds or `off`, into `out` in
-- milliseconds.
mp def atomic setKeepalive (s : &[UInt8]) (out : &mut UInt64) : Result Unit Unit := do
  if spanIs s (&"off") then
    out := 0
    return ok ()
  match parseNum s keepaliveMax with
  | ok v =>
    out := v * msPerSecond
    return ok ()
  | err _ => return err ()

-- Take the value in `s` of the key `key` of `[Peer]`, other than `AllowedIPs`, into the peer `pc`.
-- It is not atomic, because the automation does not prove `atomic` of a function that lends a
-- field of its parameter, such as `pc.psk`, to an atomic callee; its caller copies the peer.
mp def setPeer (key : PeerKey) (s : &[UInt8]) (pc : &mut PeerConf) : Result Unit Unit := do
  match key with
  | .publicKey => return parseKey s (&mut pc.statics.peer)
  | .presharedKey => return parseKey s (&mut pc.psk)
  | .endpoint => return parseEndpoint s (&mut pc.endpoint)
  | .persistentKeepalive => return setKeepalive s (&mut pc.keepalive)
  | _ => return ok ()

/-! ## Sections and lines -/

-- Note in `opts` a peer whose section ends without its public key.
mp def notePeerEnd (opts : &mut Opts) : Unit := do
  if opts.part == inPeer && opts.peerSeen == 0 then
    opts.seen := opts.seen ||| sawKeylessPeer

-- Start the peer `pc` with no pre-shared key, no endpoint and no persistent keepalive.
mp def resetPeer (pc : &mut PeerConf) : Unit := do
  pc.psk := #x"00000000000000000000000000000000 00000000000000000000000000000000"
  pc.endpoint := #x"00000000000000000000000000000000"
  pc.keepalive := 0

-- Take the section header `name`, `[Interface]` or `[Peer]`, which opens a peer up to `maxPeers`.
mp def atomic setSection (name : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  if spanIs name (&"[interface]") then
    notePeerEnd (&mut c.opts)
    c.opts.part := inInterface
    return ok ()
  let n := c.opts.peers
  if !spanIs name (&"[peer]") || n ≥ maxPeers then
    return err ()
  notePeerEnd (&mut c.opts)
  let k := n.toUsize
  resetPeer (&mut c.peers[k])
  c.opts.peers := n + 1
  c.opts.part := inPeer
  c.opts.peerSeen := 0
  return ok ()

-- Add the networks of `AllowedIPs` in `value` to the routes of the latest `[Peer]`.
mp def setAllowedIps (value : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  if c.opts.peers == 0 then
    return err ()
  return parseNets value (&mut c.routes) (c.opts.peers - 1)

-- Take the value `value` of the key `key` of the latest `[Peer]`, other than `AllowedIPs`.
mp def atomic setPeerValue (key : PeerKey) (value : &[UInt8]) (c : &mut Conf) :
    Result Unit Unit := do
  if c.opts.peers == 0 || c.opts.peers > maxPeers then
    return err ()
  let k := (c.opts.peers - 1).toUsize
  let mut pc : PeerConf := c.peers[k]
  match setPeer key value (&mut pc) with
  | ok _ =>
    c.peers[k] := pc
    return ok ()
  | err _ => return err ()

-- Take the `Key = value` line of the latest `[Peer]` whose key is `name`.
mp def setPeerKey (name : &[UInt8]) (value : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  let key := peerKey name
  match key with
  | .allowedIps => return setAllowedIps value (&mut c)
  | .publicKey =>
    c.opts.peerSeen := 1
    return setPeerValue key value (&mut c)
  | _ => return setPeerValue key value (&mut c)

-- Take the `Key = value` line `text`, which starts and ends with no blank.
mp def setKey (text : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  let mut value := text.cursor
  skipTo (&mut value) '='
  if value.len == 0 then
    return err ()
  let mut name := text.cursor
  name.dropBack value.len
  trimBack (&mut name)
  value.advance 1
  skipBlank (&mut value)
  if c.opts.part == inInterface then
    return setInterface (interfaceKey name.rest) value.rest (&mut c.priv) (&mut c.limits)
      (&mut c.opts)
  if c.opts.part == inPeer then
    return setPeerKey name.rest value.rest (&mut c)
  return err ()

-- Take the line `line`, without its newline.
mp def parseLine (line : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  let mut comment := line.cursor
  skipTo (&mut comment) '#'
  let mut text := line.cursor
  text.dropBack comment.len
  trim (&mut text)
  if text.len == 0 then
    return ok ()
  if text.peek == '[' then
    return setSection text.rest (&mut c)
  return setKey text.rest (&mut c)

-- Start a configuration with no keys, no peers, no networks and the protocol's limits.
mp def startConf (c : &mut Conf) : Unit := do
  c.limits := ⟨rekeyAfterMessages, rekeyAfterTime, rekeyAttemptTime, rekeyTimeout,
    keepaliveTimeout, loadLimit⟩
  c.opts := ⟨0, noFd, 0, beforeSections, 0, 0⟩
  c.routes.count := 0

-- Read the lines of `t` into `c`: the number of the first malformed line, counted from 1.
mp def parseLines (t : &[UInt8]) (c : &mut Conf) : Result UInt64 Unit := do
  let mut rest := t.cursor
  let mut line : UInt64 := 0
  for _ in 0...<textSize do
    if rest.len == 0 then
      break
    let text := rest.rest
    skipTo (&mut rest) '\n'
    let mut cur := text.cursor
    cur.dropBack rest.len
    if rest.len != 0 then
      rest.advance 1
    line := line +% 1
    match parseLine cur.rest (&mut c) with
    | ok _ => continue
    | err _ => return err line
  return ok ()

-- Read the configuration in `t` into `c`.
mp def parseConf (t : &[UInt8]) (c : &mut Conf) : Result ConfError Unit := do
  startConf (&mut c)
  match parseLines t (&mut c) with
  | ok _ =>
    notePeerEnd (&mut c.opts)
    if c.opts.seen != sawPrivateKey || c.opts.peers == 0 then
      return err .missingKey
    return ok ()
  | err line => return err (.badLine line)

end Millipede.Examples.Wg

mp unit
