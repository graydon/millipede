module

public import Millipede.Examples.Wg.WgText

/-!
# The configuration file of the WireGuard peer

`wg` of `Examples/Wg/Wg.lean` reads its configuration in the format that `wg setconf` reads, one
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

`parseConf` reads the text as a slice, locating delimiters with `findByte` and trimming blanks
with `trimSpan`. It gives `ok ()` when the file is well formed, `err (.badLine n)` when its line
`n` is not, and `err .missingKey` when the private key, every peer or a peer's public key is
absent. A line is malformed when it is not a section, a comment or `Key = value`, when a value is
not one of its key, when an endpoint is an IPv6 address, since the peer sends over IPv4 only, when
the routing table is full, and when it opens a seventeenth peer. Every function is safe on every
input, because slices carry their own bounds.
-/

set_option experimental.vcgen true
set_option mp.constantTime true
set_option mp.autoProve false

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The most peers a configuration has. -/
public abbrev maxPeers : Nat :=
  16

/-- The transport messages after which a new handshake starts, `2^60` as the WireGuard paper sets.
-/
public abbrev rekeyAfterMessages : UInt64 :=
  0x1000000000000000

/-- The age of a session in milliseconds after which a new handshake starts. -/
public abbrev rekeyAfterTime : UInt64 :=
  120000

/-- How long in milliseconds a handshake is retried before it is given up. -/
public abbrev rekeyAttemptTime : UInt64 :=
  90000

/-- How long in milliseconds an initiation waits for its response before it is sent again. -/
public abbrev rekeyTimeout : UInt64 :=
  5000

/-- How long in milliseconds after a transport message arrives an empty one answers it. -/
public abbrev keepaliveTimeout : UInt64 :=
  10000

/-- The initiations a second above which the responder requires a cookie. -/
public abbrev loadLimit : UInt64 :=
  64

/-- The largest interval of persistent keepalives in seconds, which `wg` keeps in 16 bits. -/
public abbrev keepaliveMax : UInt64 :=
  65535

/-- The bits of an IPv4 address, the longest prefix of an IPv4 network. -/
public abbrev ip4Bits : UInt64 :=
  32

/-- The bits of an IPv6 address, the longest prefix of an IPv6 network. -/
public abbrev ip6Bits : UInt64 :=
  128

/-- The milliseconds of a second. -/
public abbrev msPerSecond : UInt64 :=
  1000

/-- The lowest descriptor that `MillipedeDeviceFd` may name, the first after standard input,
output and error. -/
public abbrev firstFd : UInt64 :=
  3

/-- What `deviceFd` holds when the device is a TUN interface. -/
public abbrev noFd : UInt64 :=
  0xFFFFFFFFFFFFFFFF

/-- The bit of `Opts.seen` set when `PrivateKey` is given. -/
public abbrev sawPrivateKey : UInt64 :=
  1

/-- The bit of `Opts.seen` set when a peer's section ends without its `PublicKey`. -/
public abbrev sawKeylessPeer : UInt64 :=
  2

/-- Why `parseConf` refuses a configuration. This is data. -/
public inductive ConfError where
  /-- the line of this number, counted from 1, is malformed -/
  | badLine (line : UInt64)
  /-- the private key, every peer or a peer's public key is absent -/
  | missingKey
  deriving Data

/-- What `Opts.part` holds before any section. -/
public abbrev beforeSections : UInt64 :=
  0

/-- What `Opts.part` holds in `[Interface]`. -/
public abbrev inInterface : UInt64 :=
  1

/-- What `Opts.part` holds in a `[Peer]`. -/
public abbrev inPeer : UInt64 :=
  2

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
  /-- how long after a transport message arrives an empty one answers it, if nothing else is sent
  -/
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
  /-- the peer's address, a `sockaddr_in`, or zero bytes when none is given -/
  endpoint : Arr UInt8 16
  /-- the interval of persistent keepalives in milliseconds, or 0 for none -/
  keepalive : UInt64
  deriving Data

/-- The configuration. This is data. -/
public structure Conf where
  /-- the interface's static private key -/
  priv : Arr (Secret UInt8) 32
  /-- the peers, the first `opts.peers` of them in use -/
  peers : Arr PeerConf 16
  /-- the pre-shared keys of the peers, zero when none is given -/
  psks : Arr (Arr (Secret UInt8) 32) 16
  /-- the networks of every peer -/
  routes : Routes
  /-- the limits of a session -/
  limits : Limits
  /-- the scalar settings -/
  opts : Opts
  deriving Data

/-! ## Keys and networks -/

private theorem slice_borrow_eq {α : Type} {x v : List α} {k n : Nat} :
    (if k = 0 ∧ n = v.length then x = v else x = List.take n (List.drop k v)) ↔
      x = List.take n (List.drop k v) := by
  by_cases h : k = 0 ∧ n = v.length
  · simp [h]
  · simp [h]

private theorem slice_borrow_zero {α : Type} {x v : List α} {n : Nat} :
    (if n = v.length then x = v else x = List.take n v) ↔ x = List.take n v := by
  by_cases h : n = v.length
  · simp [h]
  · simp [h]

-- The key code of `[Interface]` that `name` matches, in any case.
mp def interfaceCode (name : &[UInt8]) : UInt64 := do
  if name.len < 17 then
    if spanIs name (&"privatekey") then
      return 0
    if spanIs name (&"listenport") then
      return 1
    return 9
  if spanIs name (&"millipededevicefd") then
    return 2
  if spanIs name (&"millipederekeyaftermessages") then
    return 3
  if spanIs name (&"millipederekeyaftertime") then
    return 4
  if spanIs name (&"millipederekeyattempttime") then
    return 5
  if spanIs name (&"millipederekeytimeout") then
    return 6
  if spanIs name (&"millipedekeepalivetimeout") then
    return 7
  if spanIs name (&"millipedeloadlimit") then
    return 8
  return 9

mp prove interfaceCode by
  mp_vcgen
  all_goals try have := name.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try simp only [interfaceCode.Pre, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega)

-- Parse a base64 key `s` into a secret key buffer `out`.
private mp def parseSecretKey (s : &[UInt8]) (out : &mut Arr (Secret UInt8) 32) :
    Result Unit Unit := do
  let mut tmp : Arr UInt8 32 := .replicate _ 0
  try? parseKey s (&mut tmp)
  for i in 0...<32 do
    out[i] := tmp[i]
  return ok ()

mp prove parseSecretKey by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try simp only [parseSecretKey.Pre, parseKey.Pre, sizeMax, Scalar.toNat_usize] at *)
    first | done | exact True.intro | omega

-- Parse the value `s` of an `[Interface]` key `name` into `priv`, `limits` and `opts`.
mp def setInterface (name : &[UInt8]) (s : &[UInt8]) (priv : &mut Arr (Secret UInt8) 32)
  (limits : &mut Limits) (opts : &mut Opts) : Result Unit Unit := do
  let code := interfaceCode name
  if code == 0 then
    try? parseSecretKey s (&mut priv)
    opts.seen := opts.seen ||| sawPrivateKey
    return ok ()
  if code == 1 then
    let v := try? parseNum s portMax
    opts.listenPort := v
    return ok ()
  if code ≥ 9 then
    return ok ()
  let v := try? parseNum s numberMax
  if code < 5 then
    if code == 2 then
      if v < firstFd then
        return err ()
      opts.deviceFd := v
    else if code == 3 then
      limits.rekeyAfterMessages := v
    else
      limits.rekeyAfterTime := v
  else if code < 7 then
    if code == 5 then
      limits.rekeyAttemptTime := v
    else
      limits.rekeyTimeout := v
  else
    if code == 7 then
      limits.keepaliveTimeout := v
    else
      limits.loadLimit := v
  return ok ()

mp prove setInterface by
  mp_vcgen
  all_goals try have := name.bounded
  all_goals try have := s.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [setInterface.Pre, parseNum.Pre, decide_eq_true_eq, UInt64.le_iff_toNat_le,
              UInt64.reduceToNat, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega)

-- Parse one IPv4 or IPv6 CIDR entry `s` into `routes` under `slot`.
mp def parseNet (s : &[UInt8]) (routes : &mut Routes) (slot : UInt64) : Result Unit Unit := do
  let slash := findByte s '/'
  let rawAddr := &s[0...<slash]
  let a := trimSpan rawAddr
  let addr := &rawAddr[a.lo...<a.hi]
  let colon := findByte addr ':'
  let v6 := colon < addr.len
  let mut bits : UInt64 := ip4Bits
  if v6 then
    bits := ip6Bits
  if slash < s.len then
    let rawPfx := &s[slash + 1...<s.len]
    let p := trimSpan rawPfx
    let b := try? parseNum (&rawPfx[p.lo...<p.hi]) bits
    bits := b
  let mut k : Key := ⟨false, 0, 0⟩
  if v6 then
    try? parseIp6 addr (&mut k)
    k.v6 := true
  else
    let ip := try? parseIp addr
    k.lo := ip
  if addRoute (&mut routes) k.v6 k.hi k.lo bits slot then
    return ok ()
  return err ()

mp prove parseNet by
  mp_vcgen
  all_goals try have := s.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [parseNet.Pre, findByte.Post, trimSpan.Post, parseNum.Pre, Slice.len,
              Slice.toList_toVector, Nat.sub_zero, Nat.zero_add, Nat.add_zero, slice_borrow_eq,
              slice_borrow_zero, List.drop_zero, ite_true, true_and, and_self, Nat.zero_le,
              decide_eq_true_eq, UInt64.reduceToNat, Scalar.toNat_usize, Scalar.bound_usize,
              sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega
        |
          (simp_all only [List.length_take, List.length_drop, true_and];
           first
           | done
           | omega))

-- Parse a comma-separated list of networks `s` into `routes` under `slot`.
mp def parseNets (s : &[UInt8]) (routes : &mut Routes) (slot : UInt64) : Result Unit Unit := do
  let mut pos : usize := 0
  let mut good := true
  for _ in 0...<maxRoutes
      invariant pref _ => pos' ≤ s.len do
    if good then
      if pos < s.len then
        let rest := &s[pos...<s.len]
        let comma := findByte rest ','
        let raw := &rest[0...<comma]
        let item := trimSpan raw
        if comma < rest.len then
          pos := pos + comma + 1
        else
          pos := s.len
        match parseNet (&raw[item.lo...<item.hi]) (&mut routes) slot with
        | ok _ =>
          good := true
        | err _ =>
          good := false
  if !good then
    return err ()
  if pos < s.len then
    return err ()
  return ok ()

mp prove parseNets by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [parseNets.Pre, findByte.Post, trimSpan.Post, Slice.len,
              Slice.toList_toVector, Nat.sub_zero, Nat.zero_add, Nat.add_zero, slice_borrow_eq,
              true_and, Nat.zero_le, decide_eq_true_eq, Nat.not_le, Scalar.toNat_usize,
              Scalar.bound_usize, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega
        |
          (simp_all only [List.length_take, List.length_drop, true_and];
           first
           | done
           | omega))

/-! ## Peer keys, sections and lines -/

-- Flag `sawKeylessPeer` if closing a `[Peer]` section without seeing `PublicKey`.
mp def notePeerEnd (opts : &mut Opts) : Unit := do
  if opts.part == inPeer then
    if opts.peerSeen == 0 then
      opts.seen := opts.seen ||| sawKeylessPeer

mp prove notePeerEnd by
  mp_vcgen
  all_goals
    first
    | done
    | exact True.intro

-- Enter a `[Interface]` or `[Peer]` section header.
mp def setSection (name : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  if spanIs name (&"[interface]") then
    notePeerEnd (&mut c.opts)
    c.opts.part := inInterface
    return ok ()
  let n := c.opts.peers
  if !spanIs name (&"[peer]") then
    return err ()
  if n ≥ maxPeers then
    return err ()
  notePeerEnd (&mut c.opts)
  let k := n.toUsize
  c.psks[k] := .replicate _ 0
  c.peers[k].endpoint := .replicate _ 0
  c.peers[k].keepalive := 0
  c.opts.peers := n + 1
  c.opts.part := inPeer
  c.opts.peerSeen := 0
  return ok ()

mp prove setSection by
  mp_vcgen
  all_goals try have := name.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [setSection.Pre, decide_eq_true_eq, Bool.not_eq_true', UInt64.le_iff_toNat_le,
              Scalar.toNat_u64, Scalar.bound_u64, UInt64.reduceToNat, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega)

-- Parse one non-`AllowedIPs` `[Peer]` key `name = s` into `pc` and `peerSeen`.
mp def setPeer (name : &[UInt8]) (s : &[UInt8]) (pc : &mut PeerConf)
    (peerSeen : &mut UInt64) : Result Unit Unit := do
  if spanIs name (&"publickey") then
    peerSeen := 1
    return parseKey s (&mut pc.statics.peer)
  if spanIs name (&"endpoint") then
    return parseEndpoint s (&mut pc.endpoint)
  if spanIs name (&"persistentkeepalive") then
    if spanIs s (&"off") then
      pc.keepalive := 0
      return ok ()
    let v := try? parseNum s keepaliveMax
    pc.keepalive := v * msPerSecond
    return ok ()
  return ok ()

mp prove setPeer by
  mp_vcgen
  all_goals try have := name.bounded
  all_goals try have := s.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [setPeer.Pre, parseNum.Pre, parseNum.Post, Scalar.toNat_u64, Scalar.bound_u64,
              UInt64.reduceToNat, sizeMax] at *)
        (try have := h_parseNum _ h_parseNum_ok)
        first
        | done
        | exact True.intro
        | omega)

-- Apply a `[Peer]` line `name = value` to `c`.
mp def setPeerKey (name : &[UInt8]) (value : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  if c.opts.peers < 1 then
    return err ()
  if c.opts.peers > maxPeers then
    return err ()
  if spanIs name (&"allowedips") then
    return parseNets value (&mut c.routes) (c.opts.peers - 1)
  let k := c.opts.peers.toUsize - 1
  if spanIs name (&"presharedkey") then
    return parseSecretKey value (&mut c.psks[k])
  let mut pc : PeerConf := c.peers[k]
  let mut seen := c.opts.peerSeen
  try? setPeer name value (&mut pc) (&mut seen)
  c.peers[k] := pc
  c.opts.peerSeen := seen
  return ok ()

mp prove setPeerKey by
  mp_vcgen
  all_goals try have := name.bounded
  all_goals try have := value.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [setPeerKey.Pre, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
              Scalar.toNat_usize, Scalar.toNat_u64, UInt64.reduceToNat, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega)

-- Parse one line of configuration text into `c`.
mp def parseLine (line : &[UInt8]) (c : &mut Conf) : Result Unit Unit := do
  let hash := findByte line '#'
  let raw := &line[0...<hash]
  let sp := trimSpan raw
  if sp.lo == sp.hi then
    return ok ()
  let text := &raw[sp.lo...<sp.hi]
  if text[0] == '[' then
    return setSection text (&mut c)
  let eq := findByte text '='
  if eq == text.len then
    return err ()
  let rawName := &text[0...<eq]
  let kp := trimSpan rawName
  let rawVal := &text[eq + 1...<text.len]
  let vp := trimSpan rawVal
  if c.opts.part == inInterface then
    return setInterface (&rawName[kp.lo...<kp.hi]) (&rawVal[vp.lo...<vp.hi]) (&mut c.priv)
        (&mut c.limits) (&mut c.opts)
  if c.opts.part == inPeer then
    return setPeerKey (&rawName[kp.lo...<kp.hi]) (&rawVal[vp.lo...<vp.hi]) (&mut c)
  return err ()

mp prove parseLine by
  mp_vcgen
  all_goals try have := line.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [parseLine.Pre, findByte.Post, trimSpan.Post, Slice.len,
              Slice.toList_toVector, Nat.sub_zero, Nat.zero_add, Nat.add_zero, slice_borrow_eq,
              slice_borrow_zero, List.drop_zero, ite_true, true_and, and_self, Nat.zero_le,
              beq_iff_eq, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega
        |
          (simp_all only [List.length_take, List.length_drop, true_and];
           first
           | done
           | omega))

-- Parse configuration text `t` into `c`.
public mp def parseConf (t : &[UInt8]) (c : &mut Conf) : Result ConfError Unit := do
  c.limits :=
    ⟨rekeyAfterMessages, rekeyAfterTime, rekeyAttemptTime, rekeyTimeout, keepaliveTimeout,
      loadLimit⟩
  c.opts := ⟨0, noFd, 0, beforeSections, 0, 0⟩
  c.routes.count := 0
  let mut pos : usize := 0
  let mut line : UInt64 := 0
  let mut errLine : UInt64 := 0
  for _ in 0...<textSize
      invariant pref _ => pos' ≤ t.len do
    if errLine == 0 then
      if pos < t.len then
        let rest := &t[pos...<t.len]
        let nl := findByte rest '\n'
        if nl < rest.len then
          pos := pos + nl + 1
        else
          pos := t.len
        line := line +% 1
        match parseLine (&rest[0...<nl]) (&mut c) with
        | ok _ =>
          errLine := 0
        | err _ =>
          errLine := line
  if errLine != 0 then
    return err (.badLine errLine)
  notePeerEnd (&mut c.opts)
  if c.opts.seen != sawPrivateKey || c.opts.peers == 0 then
    return err .missingKey
  return ok ()

mp prove parseConf by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := t.bounded
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | ( (try
            simp only [parseConf.Pre, findByte.Post, Slice.len, Slice.toList_toVector, Nat.sub_zero,
              Nat.zero_add, Nat.add_zero, slice_borrow_eq, true_and, Nat.zero_le, decide_eq_true_eq,
              Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega
        |
          (simp_all only [List.length_take, List.length_drop];
           first
           | done
           | omega))

end Millipede.Examples.Wg

mp unit
