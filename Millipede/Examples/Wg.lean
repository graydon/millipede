module

public import Millipede.Examples.WgHandshake
public import Millipede.Examples.WgTransport
public import Millipede.Examples.WgIo

/-!
# A WireGuard peer over UDP

`wg CONFIG` is the initiator of a WireGuard session with one peer on the loopback address. The
file `CONFIG` holds 98 bytes: the peer's UDP port, big-endian, the initiator's static private key,
the peer's static public key and the pre-shared key. `wg` takes an ephemeral key and its index from
`/dev/urandom` and the time from the clock, sends the handshake's initiation, and waits for the
response. Once a response holds, it sends a small IPv4 packet in each of 20 transport messages,
with the counters 0 to 19, each after the echo of the one before, and checks that each echo is the
packet it sent. It refuses every datagram that is not a response or an echo it expects: a forged
response, a forged echo, and an echo whose counter is not above the last one it accepted. After
the twentieth echo it prints `wg: 20 echoed, N rejected`, where N counts the refusals, and exits
with status 0. It exits with 2 when the configuration cannot be read, with 1 when a system call
fails, and with 3 when an authentic echo is not the packet sent.

`wgInit` reads the configuration and the random bytes, makes the socket and sends the initiation.
Each `wgStep` receives one datagram with the C function `recvFrom` and answers it with at most one
transport message. The handshake and the transport are the functions of
`Examples/WgHandshake.lean` and `Examples/WgTransport.lean`. Cookies, rekeying and timers are not
built, and the peer never resends its initiation.

The root keeps the keys as bytes. A variable has one label, so a root holding a secret key would
make the datagrams and counters secret too, and the step could not branch on them. The
handshake's functions take the keys as secret arguments and release the keys they derive through
`storeKey`, so the label check covers those functions but not the root.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Examples.X25519

/-! ## Slices of the root's arrays

A slice is taken only of an array variable or of an array behind a reference, so these functions
take the root's arrays by reference and lend their slices onwards.
-/

-- Send the first `len` bytes of `out` on `fd` to `addr`.
mp def sendOut (fd : UInt64) (out : &Arr UInt8 256) (len : usize) (addr : &Arr UInt8 16)
    requires len ≤ 256 : usize := do
  return sysSendTo fd (&out[0...<len]) 0 (&addr[0...<16])

-- Receive a datagram on `fd` into `d` and its sender's address into `src`: its length, or a
-- number above 256 on an error.
mp def receive (fd : UInt64) (d : &mut Arr UInt8 256) (src : &mut Arr UInt8 16) : usize := do
  return recvFrom fd (&mut d[0...<256]) (&mut src[0...<16])

-- Seal the packet `pkt` as the transport message `c` into `out`.
mp def sealPacket (key : &Arr UInt8 32) (receiver : UInt64) (c : UInt64) (pkt : &Arr UInt8 48)
    (out : &mut Arr UInt8 256) : usize := do
  return sealData (&key) receiver c (&pkt[0...<48]) (&mut out)

-- Open the transport message of `n` bytes in `d` with the counter `c` and compare it with `pkt`.
mp def openEcho (key : &Arr UInt8 32) (c : UInt64) (d : &Arr UInt8 256) (n : usize)
    (pkt : &Arr UInt8 48) requires n ≤ 256 : UInt64 := do
  return openData (&key) c (&d[0...<n]) (&pkt[0...<48])

-- Consume the response in the first 92 bytes of `d`.
mp def consumeResp (st : &Statics) (priv psk eph ck h : &Arr UInt8 32) (d : &Arr UInt8 256)
    (send : &mut Arr UInt8 32) (recv : &mut Arr UInt8 32) : Bool := do
  return consume (&st) (&priv) (&psk) (&eph) (&ck) (&h) (&d[0...<92]) (&mut send) (&mut recv)

/-! ## The reactor -/

mp def wgInit (r : &mut WgRoot) : Unit := do
  if !readConfig (&mut r.line) then
    let _ := sysExit 2
    return
  loadConfig (&mut r.line) (&mut r.net) (&mut r.statics) (&mut r.keys)
  if !readRandom (&mut r.line) (&mut r.keys) (&mut r.sender) then
    let _ := sysExit 1
    return
  r.net.fd := sysSocket 2 2 0
  if r.net.fd ≥ 0x8000000000000000 then
    let _ := sysExit 1
    return
  publicKey (&r.keys.priv) (&mut r.statics.pub)
  let mut tsp : Arr UInt8 16 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let got := clockTime 0 (&mut tsp[0...<16])
  if got != 0 then
    let _ := sysExit 1
    return
  let mut ts : Arr UInt8 12 := #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  tai64n (&tsp) (&mut ts)
  if !initiation (&r.statics) (&r.keys.priv) (&r.keys.eph) r.sender (&ts) (&mut r.keys.ck)
      (&mut r.h) (&mut r.net.out) then
    let _ := sysExit 1
    return
  let _ := sendOut r.net.fd (&r.net.out) 148 (&r.net.addr)
  r.prog.initSent := true

-- Send the next transport message, whose counter is the number sent so far.
mp def sendNext (r : &mut WgRoot) : Unit := do
  if r.prog.sent ≥ 0xFFFFFFFF then
    let _ := sysExit 1
    return
  makePacket r.prog.sent (&mut r.pkt)
  let len := sealPacket (&r.keys.send) r.receiver r.prog.sent (&r.pkt) (&mut r.net.out)
  if len == 0 || len > 256 then
    let _ := sysExit 1
    return
  let _ := sendOut r.net.fd (&r.net.out) len (&r.net.addr)
  r.prog.sent := r.prog.sent + 1

-- Take a datagram of `n` bytes while waiting for the response: consume it when it is a response
-- to this initiator whose checks hold, and send the first transport message, and otherwise
-- refuse it.
mp def onResponse (r : &mut WgRoot) (n : usize) requires n ≤ 256 : Unit := do
  if !r.prog.initSent || n != 92 || r.net.datagram[0] != 2 ||
      le32At (&r.net.datagram) 8 != r.sender then
    r.prog.rejected := r.prog.rejected +% 1
    return
  if !consumeResp (&r.statics) (&r.keys.priv) (&r.keys.psk) (&r.keys.eph) (&r.keys.ck) (&r.h)
      (&r.net.datagram) (&mut r.keys.send) (&mut r.keys.recv) then
    r.prog.rejected := r.prog.rejected +% 1
    return
  r.receiver := le32At (&r.net.datagram) 4
  r.prog.ready := true
  sendNext (&mut r)

-- Take a datagram of `n` bytes once the transport is ready: accept it when it is an authentic echo
-- with a counter above the last one accepted, and send the next transport message or finish after
-- the last, and otherwise refuse it.
mp def onData (r : &mut WgRoot) (n : usize) requires n ≤ 256 : Unit := do
  if n < 32 || r.net.datagram[0] != 4 || le32At (&r.net.datagram) 4 != r.sender then
    r.prog.rejected := r.prog.rejected +% 1
    return
  let c := le64At (&r.net.datagram) 8
  if c < r.prog.recvNext || c ≥ 0xFFFFFFFF then
    r.prog.rejected := r.prog.rejected +% 1
    return
  let verdict := openEcho (&r.keys.recv) c (&r.net.datagram) n (&r.pkt)
  if verdict == 0 then
    r.prog.rejected := r.prog.rejected +% 1
    return
  if verdict != 1 then
    let _ := sysExit 3
    return
  r.prog.recvNext := c + 1
  r.prog.echoed := r.prog.echoed +% 1
  if r.prog.echoed ≥ 20 then
    finish (&r.prog)
    return
  sendNext (&mut r)

mp def wgStep (r : &mut WgRoot) : Unit := do
  r.net.datagram[0] := 0
  let n := receive r.net.fd (&mut r.net.datagram) (&mut r.net.src)
  if n > 256 then
    let _ := sysExit 1
    return
  if r.prog.initSent && r.net.datagram[0] == 2 then
    r.prog.responded := true
  if r.prog.ready then
    onData (&mut r) n
  else
    onResponse (&mut r) n

mp program wg units [Millipede.Lib.Sys, Millipede.Lib.Io, Millipede.Lib.Args, Millipede.Lib.Bytes,
  Millipede.Examples.CtA, Millipede.Examples.Poly1305,
  Millipede.Examples.Aead, Millipede.Examples.Blake2s, Millipede.Examples.Hkdf,
  Millipede.Examples.Field25519, Millipede.Examples.X25519, Millipede.Examples.WgNoise,
  Millipede.Examples.WgHandshake, Millipede.Examples.WgTransport, Millipede.Examples.WgIo]
  (root : WgRoot) init wgInit step wgStep invariant fun _ => True

end Millipede.Examples.Wg

mp unit
