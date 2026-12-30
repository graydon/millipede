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
set_option mp.autoProve false

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib Millipede.Lib.Sys Millipede.Lib.Args Millipede.Lib.Crypto.X25519

/-- Reading a file neither sends nor receives a datagram nor starts a session. -/
theorem quiet_of_reads {t : List Event} (reads : Trace.Always ReadsFile t) : Trace.Always Quiet t :=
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

/-- Reading from a file descriptor is quiet. -/
private theorem quiet_read {e : Event} (h : e.call.name = ExternName.syscall 0) : Quiet e :=
  quiet_of_name (by simp [h, sendName]) (by simp [h, recvName]) (by simp [h])

/-- Closing a file descriptor is quiet. -/
private theorem quiet_close {e : Event} (h : e.call.name = ExternName.syscall 3) : Quiet e :=
  quiet_of_name (by simp [h, sendName]) (by simp [h, recvName]) (by simp [h])

/-- Opening a socket is quiet. -/
private theorem quiet_sockOpen {e : Event} (h : e.call.name = ExternName.syscall 41) : Quiet e :=
  quiet_of_name (by simp [h, sendName]) (by simp [h, recvName]) (by simp [h])

/-- Binding a socket is quiet. -/
private theorem quiet_sockBind {e : Event} (h : e.call.name = ExternName.syscall 49) : Quiet e :=
  quiet_of_name (by simp [h, sendName]) (by simp [h, recvName]) (by simp [h])

private theorem cast_sizeMax : ((2 ^ 32 - 1 : Nat) : Int) = 4294967295 :=
  rfl

-- Print `wg: config line N is malformed`, where `N` is `line`, on standard error and exit with 2.
private theorem noTunWrite_of_reads {t : List Event} (reads : Trace.Always ReadsFile t) :
    Trace.Always NoTunWrite t := fun e he =>
  noTunWrite_of_ne
    (by
      have h := reads e he
      simp only [ReadsFile] at h
      rcases h with h | h | h <;> simp [h])

mp def failLine (line : UInt64) ensures QuietStep events : Unit := do
  let mut buf : Arr UInt8 64 := "wg: config line " ++ .replicate _ 0
  let mut digits : Arr UInt8 20 := .replicate _ 0
  let first := decimal line (&mut digits)
  let mut pos : usize := 16
  for k in 0...<20
      invariant pref _ => 16 ≤ pos' ∧ pos' ≤ 16 + pref.length do
    if first ≤ k then
      buf[pos] := digits[k]
      pos := pos + 1
  let tail : Arr UInt8 16 := #b" is malformed\n\x00\x00"
  for i in 0...<14 do
    buf[pos + i] := tail[i]
  buf[0] := 'w'
  let _ := fdWrite 2 (&buf[0...<pos + 14])
  let _ := sysExit 2

mp prove failLine by
  intro ctx meets world
  have h_w := fdWrite.triple ctx
  have h_e := sysExit.triple ctx
  mp_vcgen [h_w, h_e]
  all_goals try clear h_w h_e meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    first
    | done
    | exact True.intro
    | omega
    | trivial
    | ( (try mp_split_hyps)
        (try
            simp only [failLine.Pre, decimal.Post, length_range_usize, List.length_append,
              List.length_cons, List.length_nil, Scalar.toNat_usize, Scalar.bound_usize,
              sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega
        | trivial
        |
          ((try simp only [failLine.Post, QuietStep] at *);
           grind [Quiet, NoTunWrite, startsSession, Trace.always_append, Trace.always_cons,
             Trace.always_nil]))

-- Read the configuration file that argument 2 of the command line names into `text`, and parse it
-- into `conf`: false, after the exit, when it cannot be read or is malformed.
mp def readConf (line : &mut Arr UInt8 4096) (text : &mut Arr UInt8 textSize)
  (conf : &mut Conf) ensures QuietStep events : Bool := do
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
  | ok _ =>
    return true
  | err e =>
    match e with
    | .badLine line =>
      failLine line
      return false
    | .missingKey =>
      let what : Arr UInt8 49 := "config lacks PrivateKey, a peer or a PublicKey   "
      fail (&what[0...<46]) 2
      return false

mp prove readConf by
  intro ctx meets world
  have h_arg := fun line arg fallback w =>
    Effect.call_triple
      (meets "Millipede.Lib.Args.openArg" openArg.coreSpec (by simp [readConf.specs])) exact_1
      (line, arg, fallback) w
  have h_read := fdRead.triple ctx
  have h_close := fdClose.triple ctx
  have h_fail := fun what status w =>
    Effect.call_triple (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [readConf.specs]))
      exact_unit (what, status) w
  have h_fl := fun line w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.failLine"
        failLine.coreSpec (by simp [readConf.specs]))
      exact_unit line w
  dsimp only at h_arg h_fail h_fl
  mp_vcgen [h_arg, h_read, h_close, h_fail, h_fl]
  all_goals try clear h_arg h_read h_close h_fail h_fl meets
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega
        | (refine ⟨_, ‹_ = world ++ _›, ‹QuietStep _›⟩; done))
  all_goals
    ( mp_admitted_args
      (try mp_split_hyps)
      (try
          simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
            ↓Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
            Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed, Bool.and_eq_true,
            and_true, readConf.sig, openArg.sig, fail.sig, failLine.sig] at *)
      (try
          simp only [readConf.Pre, readConf.Post, openArg.Pre, openArg.Post, fail.Pre, fail.Post,
            failLine.Pre, failLine.Post, QuietStep, Slice.len, sizeMax] at *)
      (try mp_split_hyps))
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega)
  all_goals
    try
      (refine ⟨_, by (simp_all only [List.append_assoc]; rfl), ?_, ?_⟩ <;>
          ( try simp only [Trace.always_append, Trace.always_cons, Trace.always_nil, and_true];
            repeat'
              first
              | assumption
              | (apply quiet_of_reads; assumption; done)
              | (apply noTunWrite_of_reads; assumption; done)
              | (apply quiet_read; assumption)
              | (apply quiet_close; assumption)
              |
                (apply noTunWrite_of_ne; (try simp_all);
                 (first
                   | done
                   | decide))
              |
                (apply noTunWrite_of_ne_cons; (try simp_all);
                 (first
                   | done
                   | decide))
              | apply And.intro))
  all_goals
    try
      (exfalso;
       (try
           simp only [decide_eq_true_eq, Signed.lt_i64, Signed.le_i64,
             Signed.toInt_ofNat_i64 (Nat.zero_le sizeMax),
             Signed.toInt_ofNat_i64 (by decide : 8192 ≤ sizeMax), cast_sizeMax] at *);
       first
       | done
       | omega)
  all_goals
    try
      ((try
           simp_all only [Vector.length_toList, Vector.toList_mk, List.length_cons, List.length_nil,
             List.length_take, List.drop_zero, Nat.sub_zero, Nat.reduceEqDiff, Core.layBytes_length,
             and_self, ite_false, ite_true, true_and]);
       first
       | done
       | omega)

-- A non-blocking UDP socket, bound to the port `port` of every address when it is not 0: its
-- descriptor, or a negative number on an error.
mp def openSocket (port : UInt64) ensures QuietStep events : Int64 := do
  if port > 65535 then
    return -1
  let fd := socketOpen 2 0x802 0
  if fd < 0 || port == 0 then
    return fd
  let addr : Arr UInt8 16 :=
    #v[2, 0, lowByte (port >>> 8), lowByte port, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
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
    first
    | done
    | exact True.intro
    | omega
    | (refine ⟨[], (List.append_nil world).symm, quietStep_nil⟩)
    | ( (try mp_split_hyps)
        (try
            simp only [openSocket.Pre, openSocket.Post, QuietStep, Scalar.toNat_u64,
              UInt64.reduceToNat, sizeMax] at *)
        first
        | done
        | exact True.intro
        | omega
        | ( exfalso
            (try
                simp_all only [decide_eq_true_eq, Signed.lt_i64,
                  Signed.toInt_ofNat_i64 (Nat.zero_le sizeMax)])
            first
            | done
            | omega)
        |
          (refine
                ⟨_, by
                  (try simp_all only [List.append_assoc]); rfl, ?_, ?_⟩ <;>
              ( try simp only [Trace.always_append, Trace.always_cons, Trace.always_nil, and_true];
                repeat'
                  first
                  | assumption
                  | (apply quiet_sockOpen; assumption)
                  | (apply quiet_sockBind; assumption)
                  |
                    (apply noTunWrite_of_ne; (try simp_all);
                     (first
                       | done
                       | decide))
                  |
                    (apply noTunWrite_of_ne_cons; (try simp_all);
                     (first
                       | done
                       | decide))
                  | apply And.intro)))

-- The device: `devFd` when the configuration names `MillipedeDeviceFd`, or the TUN interface
-- whose name is argument 1 of the command line in `line`, non-blocking and without packet info.
mp def openTun (devFd : UInt64) (line : &mut Arr UInt8 4096) ensures QuietStep events : Int64 := do
  if devFd != 0xFFFFFFFFFFFFFFFF then
    return bitsToInt64 devFd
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
    Effect.call_triple
      (meets "Millipede.Lib.Args.readCmdline" readCmdline.coreSpec (by simp [openTun.specs]))
      exact_1 line w
  have h_open := openAt.triple ctx
  have h_ioctl := fdIoctl.triple ctx
  mp_vcgen [h_cmd, h_open, h_ioctl]
  all_goals try clear h_cmd h_open h_ioctl meets
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.bounds_of_split ‹_ = _ ++ _ :: _›
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega
        | (refine ⟨[], (List.append_nil world).symm, quietStep_nil⟩))
  all_goals
    ( mp_admitted_args
      (try mp_split_hyps)
      (try
          simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, and_true, openTun.sig,
            readCmdline.sig] at *)
      (try
          simp only [openTun.Pre, openTun.Post, readCmdline.Pre, readCmdline.Post, argStart.Pre,
            argStart.Post, argEnd.Pre, argEnd.Post, QuietStep, Scalar.toNat_usize,
            Scalar.bound_usize, sizeMax] at *)
      (try mp_split_hyps))
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega)
  all_goals
    try
      (refine ⟨_, by (simp_all only [List.append_assoc]; rfl), ?_, ?_⟩ <;>
          ( try simp only [Trace.always_append, Trace.always_cons, Trace.always_nil, and_true];
            repeat'
              first
              | assumption
              | (apply quiet_of_reads; assumption; done)
              | (apply noTunWrite_of_reads; assumption; done)
              | (apply quiet_open; assumption)
              | (apply quiet_ioctl; assumption)
              |
                (apply noTunWrite_of_ne; (try simp_all);
                 (first
                   | done
                   | decide))
              |
                (apply noTunWrite_of_ne_cons; (try simp_all);
                 (first
                   | done
                   | decide))
              | apply And.intro))
  all_goals
    try
      (exfalso;
       (try
           simp only [decide_eq_true_eq, Signed.lt_i64,
             Signed.toInt_ofNat_i64 (Nat.zero_le sizeMax)] at *);
       first
       | done
       | omega)
  all_goals
    try
      ((try
           simp_all only [Vector.length_toList, Vector.toList_mk, List.drop_zero, Nat.sub_zero,
             Core.layBytes_length, and_self, ite_true]);
       first
       | done
       | omega)

-- Open `/dev/urandom`, the UDP socket and the device, make it non-blocking, and read the clock.
mp def openDevs (iface : &mut Iface) (line : &mut Arr UInt8 4096) (port devFd : UInt64) ensures
  QuietStep events : Bool := do
  let random : Arr UInt8 12 := "/dev/urandom"
  let rand := openAt (&random[0...<12]) 0 0
  let udp := openSocket port
  let dev := openTun devFd (&mut line)
  if rand < 0 || udp < 0 || dev < 0 then
    return false
  iface.rand := rand.toUInt64
  iface.udp := udp.toUInt64
  iface.dev := dev.toUInt64
  if fdNonblock iface.dev != 0 then
    return false
  if !readClock (&mut iface.now) then
    return false
  return true

mp prove openDevs by
  intro ctx meets world
  have h_open := openAt.triple ctx
  have h_sock := fun port w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openSocket"
        openSocket.coreSpec (by simp [openDevs.specs]))
      exact_nil port w
  have h_tun := fun devFd line w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openTun"
        openTun.coreSpec (by simp [openDevs.specs]))
      exact_1 (devFd, line) w
  have h_nb := fdNonblock.triple ctx
  have h_clk := fun now w =>
    Effect.call_triple
      (meets "Millipede.Examples.Wg.readClock" readClock.coreSpec (by simp [openDevs.specs]))
      exact_1 now w
  dsimp only at h_sock h_tun h_clk
  mp_vcgen [h_open, h_sock, h_tun, h_nb, h_clk]
  all_goals try clear h_open h_sock h_tun h_nb h_clk meets
  all_goals
    try
      (first
        | done
        | exact True.intro
        | contradiction
        | omega
        | (refine ⟨[], (List.append_nil world).symm, quietStep_nil⟩))
  all_goals
    ( mp_admitted_args
      (try mp_split_hyps)
      (try
          simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
            Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
            Millipede.Core.Ty.admitsPassed, Bool.and_eq_true, and_true, openDevs.sig,
            openSocket.sig, openTun.sig, readClock.sig] at *)
      (try
          simp only [openDevs.Pre, openDevs.Post, openSocket.Pre, openSocket.Post, openTun.Pre,
            openTun.Post, readClock.Pre, readClock.Post, QuietStep, sizeMax] at *)
      (try mp_split_hyps))
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega)
  all_goals
    try
      (refine ⟨_, by (simp_all only [List.append_assoc]; rfl), ?_, ?_⟩ <;>
          ( try simp only [Trace.always_append, Trace.always_cons, Trace.always_nil, and_true];
            repeat'
              first
              | assumption
              | (apply quiet_open; assumption)
              | (apply quiet_nonblock; assumption)
              |
                (apply noTunWrite_of_ne; (try simp_all);
                 (first
                   | done
                   | decide))
              |
                (apply noTunWrite_of_ne_cons; (try simp_all);
                 (first
                   | done
                   | decide))
              | apply And.intro))
  all_goals
    try
      (exfalso;
       (try
           simp only [decide_eq_true_eq, Signed.lt_i64,
             Signed.toInt_ofNat_i64 (Nat.zero_le sizeMax)] at *);
       first
       | done
       | omega)

-- Read the configuration, open `/dev/urandom`, the socket and the device, and read the clock:
-- false, after the exit, when one of them fails.
public mp def setup (iface : &mut Iface) (input : &mut Input) ensures QuietStep events : Bool := do
  if !readConf (&mut input.line) (&mut input.text) (&mut input.conf) then
    return false
  iface.priv := input.conf.priv
  iface.cookieSecret := .replicate _ 0
  iface.cookieSecretAt := 0
  iface.loadWindowAt := 0
  iface.loadCount := 0
  iface.limits := input.conf.limits
  iface.routes := input.conf.routes
  iface.peers := input.conf.opts.peers
  publicKey (&iface.priv) (&mut iface.pub)
  if
      !openDevs (&mut iface) (&mut input.line) input.conf.opts.listenPort
          input.conf.opts.deviceFd then
    let what : Arr UInt8 32 := "cannot open a descriptor        "
    fail (&what[0...<24]) 1
    return false
  return true

mp prove setup by
  intro ctx meets world
  have h_rc := fun line text conf w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.readConf"
        readConf.coreSpec (by simp [setup.specs]))
      (exact_pair (exact_pair exact_1)) (line, text, conf) w
  have h_devs := fun iface line port devFd w =>
    Effect.call_triple
      (meets "_private.Millipede.Examples.Wg.WgSetup.0.Millipede.Examples.Wg.openDevs"
        openDevs.coreSpec (by simp [setup.specs]))
      (exact_pair exact_1) (iface, line, port, devFd) w
  have h_fail := fun what status w =>
    Effect.call_triple (meets "Millipede.Examples.Wg.fail" fail.coreSpec (by simp [setup.specs]))
      exact_unit (what, status) w
  dsimp only at h_rc h_devs h_fail
  mp_vcgen [h_rc, h_devs, h_fail]
  all_goals try clear h_rc h_devs h_fail meets
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega
        | (refine ⟨[], (List.append_nil world).symm, quietStep_nil⟩))
  all_goals
    ( mp_admitted_args
      (try mp_split_hyps)
      (try
          simp (disch := mp_admits_disch) only [↓Millipede.Data.admits_of_fits,
            ↓Millipede.Effect.admitsPassed_slice, Millipede.Core.Sig.admitsArgs,
            Millipede.Core.admitsArgList, Millipede.Core.Ty.admitsPassed, Bool.and_eq_true,
            and_true, setup.sig, readConf.sig, openDevs.sig, fail.sig] at *)
      (try
          simp only [setup.Pre, setup.Post, readConf.Pre, readConf.Post, openDevs.Pre,
            openDevs.Post, fail.Pre, fail.Post, QuietStep, Slice.len, sizeMax] at *)
      (try mp_split_hyps))
  all_goals
    try
      (first
        | done
        | exact True.intro
        | omega)
  all_goals
    try
      (refine ⟨_, by (simp_all only [List.append_assoc]; rfl), ?_, ?_⟩ <;>
          ( try simp only [Trace.always_append];
            repeat'
              first
              | assumption
              | apply And.intro))
  all_goals
    try
      ((try
           simp_all only [Vector.toList_mk, List.length_cons, List.length_nil, List.length_take,
             List.drop_zero, Nat.sub_zero, Nat.reduceEqDiff, ite_false, true_and]);
       first
       | done
       | omega)

end Millipede.Examples.Wg

mp unit
