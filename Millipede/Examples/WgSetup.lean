module

public import Millipede.Examples.WgIo

/-!
# Setting the WireGuard peer up

`setup` reads the command line `wg IFNAME CONFIG` and the configuration file `CONFIG`, opens
`/dev/urandom`, makes the UDP socket, non-blocking and bound to `ListenPort` when one is given, and
opens the device. The device is the TUN interface `IFNAME`, which `/dev/net/tun` and the request
`TUNSETIFF` of `ioctl` make, or, when the configuration names `MillipedeDeviceFd`, that inherited
descriptor, which a test passes in. Past this point the peer treats both alike: it reads one IPv4
packet per `read` and writes one per `write`.

A configuration that cannot be read or parsed ends the program with status 2 and a line on
standard error naming the line of the file at fault, and a system call that fails ends it with
status 1. Every event of `setup` neither sends nor receives a datagram nor starts a session, so
the monitor `protocol` lets it pass.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Examples.X25519

/-- Reading a file neither sends nor receives a datagram nor starts a session. -/
theorem quiet_of_reads {t : List Event} (reads : Trace.Always ReadsFile t) :
    Trace.Always Quiet t :=
  fun e he => by rcases reads e he with h | h | h <;> simp [Quiet, h]

/-- Opening a file is quiet. -/
theorem quiet_open {e : Event} (h : e.call.name = .cfn "mp_open") : Quiet e :=
  quiet_of_name (by simp [h]) (by simp [h]) (by simp [h])

/-- A request of `ioctl` is quiet. -/
theorem quiet_ioctl {e : Event} (h : e.call.name = .cfn "mp_ioctl") : Quiet e :=
  quiet_of_name (by simp [h]) (by simp [h]) (by simp [h])

/-- Making a descriptor non-blocking is quiet. -/
theorem quiet_nonblock {e : Event} (h : e.call.name = .cfn "mp_nonblock") : Quiet e :=
  quiet_of_name (by simp [h]) (by simp [h]) (by simp [h])

-- Print `wg: config line N is malformed`, where `N` is `line`, on standard error and exit with 2.
attribute [local grind =] Quiet startsSession Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
mp def failLine (line : UInt64) ensures Trace.Always Quiet events : Unit := do
  let mut buf : Arr UInt8 64 := #v['w', 'g', ':', ' ', 'c', 'o', 'n', 'f', 'i', 'g', ' ', 'l', 'i',
    'n', 'e', ' ', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut digits : Arr UInt8 20 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let first := decimal line (&mut digits)
  let mut pos : usize := 16
  for k in 0...<20 invariant pref _ => 16 ≤ pos' ∧ pos' ≤ 16 + pref.length do
    if first ≤ k then
      buf[pos] := digits[k]
      pos := pos + 1
  let tail : Arr UInt8 16 := #v[' ', 'i', 's', ' ', 'm', 'a', 'l', 'f', 'o', 'r', 'm', 'e', 'd',
    '\n', 0, 0]
  for i in 0...<14 do
    buf[pos + i] := tail[i]
  -- the first byte, `w`, stated again for the monitor
  buf[0] := 119
  let _ := sysWrite 2 (&buf[0...<pos + 14])
  let _ := sysExit 2

-- Read the configuration file that argument 2 of the command line names into `text`, and parse it
-- into `conf`: false, after the exit, when it cannot be read or is malformed.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_of_reads in
mp def readConf (line : &mut Arr UInt8 4096) (text : &mut Arr UInt8 4096) (conf : &mut Conf)
    ensures Trace.Always Quiet events : Bool := do
  let fd := openArg (&mut line) 2 0xFFFFFFFFFFFFFFFF
  if fd ≥ 0x8000000000000000 then
    let what : Arr UInt8 31 := #v['c', 'a', 'n', 'n', 'o', 't', ' ', 'o', 'p', 'e', 'n', ' ', 't',
      'h', 'e', ' ', 'c', 'o', 'n', 'f', 'i', 'g', 'u', 'r', 'a', 't', 'i', 'o', 'n', ' ', ' ']
    fail (&what[0...<29]) 2
    return false
  let n := sysRead fd (&mut text[0...<4096])
  let _ := sysClose fd
  if n ≥ 4096 then
    let what : Arr UInt8 31 := #v['c', 'a', 'n', 'n', 'o', 't', ' ', 'r', 'e', 'a', 'd', ' ', 't',
      'h', 'e', ' ', 'c', 'o', 'n', 'f', 'i', 'g', 'u', 'r', 'a', 't', 'i', 'o', 'n', ' ', ' ']
    fail (&what[0...<29]) 2
    return false
  let bad := parseConf (&text) n (&mut conf)
  if bad == 0xFFFFFFFFFFFFFFFF then
    let what : Arr UInt8 49 := #v['c', 'o', 'n', 'f', 'i', 'g', ' ', 'l', 'a', 'c', 'k', 's', ' ',
      'P', 'r', 'i', 'v', 'a', 't', 'e', 'K', 'e', 'y', ',', ' ', 'P', 'u', 'b', 'l', 'i', 'c',
      'K', 'e', 'y', ' ', 'o', 'r', ' ', 'E', 'n', 'd', 'p', 'o', 'i', 'n', 't', ' ', ' ', ' ']
    fail (&what[0...<46]) 2
    return false
  if bad != 0 then
    failLine bad
    return false
  return true

-- Take the configuration `conf` into the interface and the peer's configuration, and compute the
-- interface's public key.
mp def applyConf (conf : &Conf) (iface : &mut Iface) (pc : &mut PeerConf) : Unit := do
  iface.priv := conf.priv
  iface.limits := conf.limits
  pc.statics.peer := conf.peer
  pc.psk := conf.psk
  pc.endpoint := conf.endpoint
  pc.allowed := conf.allowed
  pc.keepalive := conf.opts.persistentKeepalive
  publicKey (&iface.priv) (&mut pc.statics.pub)

-- Open `/dev/urandom` into `rand`: its descriptor, or a number of at least `2^63` on an error.
attribute [local grind =] Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_open in
mp def openRandom (rand : &mut UInt64) ensures Trace.Always Quiet events : Unit := do
  let random : Arr UInt8 12 := #v['/', 'd', 'e', 'v', '/', 'u', 'r', 'a', 'n', 'd', 'o', 'm']
  rand := openPath (&random[0...<12]) 0 0

-- A non-blocking UDP socket, bound to the port `port` of every address when it is not 0: its
-- descriptor, or a number of at least `2^63` on an error.
attribute [local grind =] Quiet in
mp def openSocket (port : UInt64) ensures Trace.Always Quiet events : UInt64 := do
  if port > 65535 then
    return 0xFFFFFFFFFFFFFFFF
  let fd := sysSocket 2 0x802 0
  if fd ≥ 0x8000000000000000 || port == 0 then
    return fd
  let addr : Arr UInt8 16 := #v[2, 0, lowByte (port >>> 8), lowByte port, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
  let bound := sysBind fd (&addr[0...<16])
  if bound != 0 then
    return 0xFFFFFFFFFFFFFFFF
  return fd

-- The TUN interface whose name is argument 1 of the command line in `line`, non-blocking and
-- without the header of packet information: its descriptor, or a number of at least `2^63` on an
-- error.
attribute [local grind =] Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_of_reads quiet_open quiet_ioctl in
mp def openTun (line : &mut Arr UInt8 4096) ensures Trace.Always Quiet events : UInt64 := do
  let len := readCmdline (&mut line)
  let start := argStart (&line) len 1
  let stop := argEnd (&line) len start
  if stop - start == 0 || stop - start > 15 then
    return 0xFFFFFFFFFFFFFFFF
  let path : Arr UInt8 12 := #v['/', 'd', 'e', 'v', '/', 'n', 'e', 't', '/', 't', 'u', 'n']
  let fd := openPath (&path[0...<12]) 0x802 0
  if fd ≥ 0x8000000000000000 then
    return fd
  let mut ifreq : Arr UInt8 40 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0x10, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  for i in 0...<15 do
    if start + i < stop then
      ifreq[i] := line[start + i]
  let set := ioctl fd 0x400454ca (&mut ifreq[0...<40])
  if set != 0 then
    return 0xFFFFFFFFFFFFFFFF
  return fd

-- The device: the descriptor `fd` that the configuration names, or else the TUN interface that
-- argument 1 of the command line in `line` names.
mp def openDevice (fd : UInt64) (line : &mut Arr UInt8 4096) ensures Trace.Always Quiet events :
    UInt64 := do
  if fd != 0xFFFFFFFFFFFFFFFF then
    return fd
  return openTun (&mut line)

-- Read the configuration, open `/dev/urandom`, the socket and the device, and read the clock:
-- false, after the exit, when one of them fails.
attribute [local grind =] Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_nonblock in
mp def setup (iface : &mut Iface) (pc : &mut PeerConf) (input : &mut Input)
    ensures Trace.Always Quiet events : Bool := do
  if !readConf (&mut input.line) (&mut input.text) (&mut input.conf) then
    return false
  applyConf (&input.conf) (&mut iface) (&mut pc)
  let what : Arr UInt8 32 := #v['c', 'a', 'n', 'n', 'o', 't', ' ', 'o', 'p', 'e', 'n', ' ', 'a',
    ' ', 'd', 'e', 's', 'c', 'r', 'i', 'p', 't', 'o', 'r', ' ', ' ', ' ', ' ', ' ', ' ', ' ', ' ']
  openRandom (&mut iface.rand)
  let udp := openSocket input.conf.opts.listenPort
  iface.udp := udp
  let dev := openDevice input.conf.opts.deviceFd (&mut input.line)
  iface.dev := dev
  if iface.rand ≥ 0x8000000000000000 || udp ≥ 0x8000000000000000 ||
      dev ≥ 0x8000000000000000 then
    fail (&what[0...<24]) 1
    return false
  let blocking := setNonblock dev
  if blocking != 0 then
    fail (&what[0...<24]) 1
    return false
  if !readClock (&mut iface.now) then
    fail (&what[0...<24]) 1
    return false
  return true

end Millipede.Examples.Wg

mp unit
