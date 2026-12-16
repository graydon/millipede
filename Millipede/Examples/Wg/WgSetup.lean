module

public import Millipede.Examples.Wg.WgIo

/-!
# Setting the WireGuard peer up

`setup` reads the command line `wg IFNAME CONFIG` and the configuration file `CONFIG`, opens
`/dev/urandom`, makes the UDP socket, non-blocking and bound to `ListenPort` when one is given, and
opens the device. The device is the TUN interface `IFNAME`, which `/dev/net/tun` and the request
`TUNSETIFF` of `ioctl` make, or, when the configuration names `MillipedeDeviceFd`, that inherited
descriptor, which a test passes in. Past this point the peer treats both alike: it reads one IPv4
or IPv6 packet per `read` and writes one per `write`.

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
  let mut buf : Arr UInt8 64 := "wg: config line " ++ .replicate _ 0
  let mut digits : Arr UInt8 20 := .replicate _ 0
  let first := decimal line (&mut digits)
  let mut pos : usize := 16
  for k in 0...<20 invariant pref _ => 16 ≤ pos' ∧ pos' ≤ 16 + pref.length do
    if first ≤ k then
      buf[pos] := digits[k]
      pos := pos + 1
  let tail : Arr UInt8 16 := #b" is malformed\n\x00\x00"
  for i in 0...<14 do
    buf[pos + i] := tail[i]
  -- the first byte, `w`, stated again for the monitor
  buf[0] := 'w'
  let _ := fdWrite 2 (&buf[0...<pos + 14])
  let _ := sysExit 2

-- Read the configuration file that argument 2 of the command line names into `text`, and parse it
-- into `conf`: false, after the exit, when it cannot be read or is malformed.
attribute [local grind =] Quiet Trace.always_append Trace.always_cons in
attribute [local grind .] Trace.always_nil in
attribute [local grind →] quiet_of_reads in
mp def readConf (line : &mut Arr UInt8 4096) (text : &mut Arr UInt8 textSize) (conf : &mut Conf)
    ensures Trace.Always Quiet events : Bool := do
  let fd := openArg (&mut line) 2 (-1)
  if fd < 0 then
    let what : Arr UInt8 31 := "cannot open the configuration  "
    fail (&what[0...<29]) 2
    return false
  let n := fdRead fd.toUInt64 (&mut text[0...<textSize])
  let _ := fdClose fd.toUInt64
  if n < 0 || n ≥ textSize then
    let what : Arr UInt8 31 := "cannot read the configuration  "
    fail (&what[0...<29]) 2
    return false
  match parseConf (&text[0...<n.toUsize]) (&mut conf) with
  | ok _ => return true
  | err e =>
    match e with
    | .badLine line =>
      failLine line
      return false
    | .missingKey =>
      let what : Arr UInt8 49 := "config lacks PrivateKey, a peer or a PublicKey   "
      fail (&what[0...<46]) 2
      return false

-- Take the interface's part of the configuration `conf`, and compute its public key.
set_option mp.autoProve false in
mp def applyConf (conf : &Conf) (iface : &mut Iface) : Unit := do
  iface.priv := conf.priv
  iface.limits := conf.limits
  iface.routes := conf.routes
  iface.peers := conf.opts.peers
  publicKey (&iface.priv) (&mut iface.pub)

mp prove applyConf by
  mp_vcgen
  all_goals
    (try simp only [applyConf.Pre, applyConf.Post, publicKey.Pre] at *)
    first | done | exact True.intro | omega

-- Open `/dev/urandom` into `rand`: its descriptor, or a negated error number.
set_option mp.autoProve false in
mp def openRandom (rand : &mut Int64) ensures Trace.Always Quiet events : Unit := do
  let random : Arr UInt8 12 := "/dev/urandom"
  rand := openAt (&random[0...<12]) 0 0

mp prove openRandom by
  intro ctx meets world
  have h_open := openAt.triple ctx
  mp_vcgen [h_open]
  all_goals try clear h_open meets
  all_goals
    (try mp_split_hyps)
    (try simp only [openRandom.Pre, openRandom.Post, sizeMax] at *)
    first | done | exact True.intro | omega |
      grind [Trace.always_cons, Trace.always_nil, quiet_open]

-- A non-blocking UDP socket, bound to the port `port` of every address when it is not 0: its
-- descriptor, or a negative number on an error.
set_option mp.autoProve false in
mp def openSocket (port : UInt64) ensures Trace.Always Quiet events : Int64 := do
  if port > 65535 then
    return -1
  let fd := socketOpen 2 0x802 0
  if fd < 0 || port == 0 then
    return fd
  let addr : Arr UInt8 16 := #v[2, 0, lowByte (port >>> 8), lowByte port, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0]
  let bound := socketBind fd.toUInt64 (&addr[0...<16])
  if bound != 0 then
    return -1
  return fd

mp prove openSocket by
  intro ctx meets world
  have h_open := socketOpen.triple ctx
  have h_bind := socketBind.triple ctx
  mp_vcgen [h_open, h_bind]
  all_goals try clear h_open h_bind meets
  all_goals
    (try mp_split_hyps)
    (try simp only [openSocket.Pre, openSocket.Post, lowByte.Pre, sizeMax] at *)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil]⟩) |
      (refine ⟨_, ‹_ = world ++ _›, ‹Trace.Always Quiet _›⟩) |
      grind |
      grind [Quiet, Trace.always_cons, Trace.always_nil, Trace.always_append,
        List.append_nil, List.append_assoc]

-- The TUN interface whose name is argument 1 of the command line in `line`, non-blocking and
-- without the header of packet information: its descriptor, or a negative number on an error.
set_option mp.autoProve false in
mp def openTun (line : &mut Arr UInt8 4096) ensures Trace.Always Quiet events : Int64 := do
  let len := readCmdline (&mut line)
  let start := argStart (&line) len 1
  let stop := argEnd (&line) len start
  if stop - start == 0 || stop - start > 15 then
    return -1
  let path : Arr UInt8 12 := "/dev/net/tun"
  let fd := openAt (&path[0...<12]) 0x802 0
  if fd < 0 then
    return fd
  let mut ifreq : Arr UInt8 40 := .replicate 16 0 ++ #v[0x01, 0x10] ++ .replicate _ 0
  for i in 0...<15 do
    if start + i < stop then
      ifreq[i] := line[start + i]
  let set := fdIoctl fd.toUInt64 0x400454ca (&mut ifreq[0...<40])
  if set != 0 then
    return -1
  return fd

mp prove openTun by
  intro ctx meets world
  have h_cmd := fun line w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Lib.Args.readCmdline" readCmdline.coreSpec (by simp [openTun.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      line w
  have h_open := openAt.triple ctx
  have h_ioctl := fdIoctl.triple ctx
  mp_vcgen [h_cmd, h_open, h_ioctl]
  all_goals try clear h_cmd h_open h_ioctl meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, openTun.sig, readCmdline.sig] at *)
    (try simp only [openTun.Pre, openTun.Post, readCmdline.Pre, readCmdline.Post, argStart.Pre,
      argStart.Post, argEnd.Pre, argEnd.Post, Scalar.toNat_usize, Scalar.bound_usize,
      sizeMax] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil]⟩) |
      (refine ⟨_, ‹_ = world ++ _›, ‹Trace.Always Quiet _›⟩) |
      grind |
      grind [Trace.always_append, Trace.always_cons, Trace.always_nil,
        quiet_of_reads, quiet_open, quiet_ioctl, List.append_nil, List.append_assoc]

-- The device: the descriptor `fd` that the configuration names, or else the TUN interface that
-- argument 1 of the command line in `line` names.
set_option mp.autoProve false in
mp def openDevice (fd : UInt64) (line : &mut Arr UInt8 4096) ensures Trace.Always Quiet events :
    Int64 := do
  if fd != 0xFFFFFFFFFFFFFFFF then
    return bitsToInt64 fd
  return openTun (&mut line)

mp prove openDevice by
  intro ctx meets world
  have h_tun := fun line w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openTun"
        openTun.coreSpec (by simp [openDevice.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      line w
  mp_vcgen [h_tun]
  all_goals try clear h_tun meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed,
      Bool.and_eq_true, openDevice.sig, openTun.sig] at *)
    (try simp only [openDevice.Pre, openDevice.Post, openTun.Pre, openTun.Post] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      (refine ⟨[], (List.append_nil world).symm, by simp [Trace.always_nil]⟩) |
      (refine ⟨_, ‹_ = world ++ _›, ‹Trace.Always Quiet _›⟩) |
      grind

-- Read the configuration, open `/dev/urandom`, the socket and the device, and read the clock:
-- false, after the exit, when one of them fails.
set_option mp.autoProve false in
public mp def setup (iface : &mut Iface) (input : &mut Input)
    ensures Trace.Always Quiet events : Bool := do
  if !readConf (&mut input.line) (&mut input.text) (&mut input.conf) then
    return false
  applyConf (&input.conf) (&mut iface)
  let what : Arr UInt8 32 := "cannot open a descriptor        "
  let mut rand : Int64 := 0
  openRandom (&mut rand)
  let udp := openSocket input.conf.opts.listenPort
  let dev := openDevice input.conf.opts.deviceFd (&mut input.line)
  if rand < 0 || udp < 0 || dev < 0 then
    fail (&what[0...<24]) 1
    return false
  iface.rand := rand.toUInt64
  iface.udp := udp.toUInt64
  iface.dev := dev.toUInt64
  let blocking := fdNonblock iface.dev
  if blocking != 0 then
    fail (&what[0...<24]) 1
    return false
  if !readClock (&mut iface.now) then
    fail (&what[0...<24]) 1
    return false
  return true

mp prove setup by
  intro ctx meets world
  have h_rc := fun line text conf w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.readConf"
        readConf.coreSpec (by simp [setup.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (line, text, conf) w
  have h_rand := fun rand w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openRandom"
        openRandom.coreSpec (by simp [setup.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      rand w
  have h_sock := fun port w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openSocket"
        openSocket.coreSpec (by simp [setup.specs]))
      (by intro _ _ h; simp only [Prod.mk.injEq, and_true, Millipede.Data.toVal_inj] at h; exact h)
      port w
  have h_dev := fun fd line w =>
    Millipede.Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openDevice"
        openDevice.coreSpec (by simp [setup.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      (fd, line) w
  have h_fail := fun what status w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [setup.specs]))
      (by intro a b _; exact Subsingleton.elim a b) (what, status) w
  have h_nb := fdNonblock.triple ctx
  have h_clk := fun now w =>
    Millipede.Effect.call_triple
      (meets "Millipede.Examples.Wg.readClock" readClock.coreSpec (by simp [setup.specs]))
      (by intro _ _ h
          simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at h
          simp [Prod.ext_iff, h])
      now w
  dsimp only at h_rc h_rand h_sock h_dev h_fail h_clk
  mp_vcgen [h_rc, h_rand, h_sock, h_dev, h_fail, h_nb, h_clk]
  all_goals try clear h_rc h_rand h_sock h_dev h_fail h_nb h_clk meets
  all_goals
    mp_admitted_args
    (try mp_split_hyps)
    (try simp (disch := mp_admits_disch) only [↓ Millipede.Data.admits_of_fits,
      ↓ Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
      Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed, Bool.and_eq_true,
      setup.sig, readConf.sig, openRandom.sig, openSocket.sig, openDevice.sig, fail.sig,
      readClock.sig] at *)
    (try simp only [setup.Pre, setup.Post, readConf.Pre, readConf.Post, applyConf.Pre,
      openRandom.Pre, openRandom.Post, openSocket.Pre, openSocket.Post, openDevice.Pre,
      openDevice.Post, fail.Pre, fail.Post, readClock.Pre, readClock.Post,
      Slice.len, sizeMax] at *)
    (try mp_split_hyps)
    first | done | exact True.intro | omega |
      grind [Trace.always_append, Trace.always_cons, Trace.always_nil, quiet_nonblock,
        List.append_nil, List.append_assoc]

end Millipede.Examples.Wg

mp unit
