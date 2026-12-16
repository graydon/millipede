//! The test of the WireGuard peer `wg` of Millipede/Examples/Wg/Wg.lean against boringtun, run by
//! scripts/test-examples.sh as `wg-harness WG`, and the peer of scripts/examples/wg/tun-test.sh.
//!
//! The harness plays the responder with boringtun's `noise::Tunn` on a UDP socket of 127.0.0.1. It
//! writes a configuration for `wg` in the format of `wg setconf`, with fixed test keys in base64,
//! and starts `WG wgtest CONFIG`, whose device is one end of a `socketpair(AF_UNIX, SOCK_DGRAM)`
//! that the harness passes as descriptor 3 and names with `MillipedeDeviceFd`. An IPv4 packet the
//! harness writes to its end comes out of boringtun's `decapsulate`, and a packet it seals with
//! `encapsulate` and sends comes out of its end. Each packet carries a number at bytes 20 to 24, so
//! the harness checks that each packet arrives unchanged and exactly once. It runs these cases:
//!
//! - malformed configurations, which `wg` must refuse with status 2 and a line naming the line at
//!   fault;
//! - the main run, from a `wg-quick` file with comments and keys `wg` ignores: two forged responses
//!   before the true one, 64 packets sent out of order and each twice, a packet older than the
//!   window after 2200 newer ones, a replay, a forged message and a packet from outside
//!   `AllowedIPs`, none of which may come out, then thousands of packets each way with a rekey
//!   every 1000 messages `wg` sends, and packets sealed under the old keys delivered after each
//!   rekey, which `wg` must still accept;
//! - the timers' run: the first initiation is dropped, so the second must follow after
//!   `MillipedeRekeyTimeout` with a new index, and a keepalive must follow a packet received after
//!   `MillipedeKeepaliveTimeout`, and none while nothing is received;
//! - the persistent keepalive's run, in which a keepalive must follow each second of quiet;
//! - the run that gives up: no initiation is answered, so `wg` must stop after
//!   `MillipedeRekeyAttemptTime` and start again when a packet arrives on its device;
//! - the responder's run: `wg` has no endpoint and listens on its `ListenPort`, boringtun
//!   initiates, and `wg` must answer, send nothing in the session until boringtun's first transport
//!   message arrives, and then carry packets both ways, and follow boringtun when it moves to
//!   another port;
//! - the unconfirmed run: boringtun initiates and then sends nothing, and a packet is written to
//!   `wg`'s device, which `wg` must keep, start a handshake for, and send in its own session;
//! - the run with two peers, whose networks nest: `wg` must start a session with each, send each
//!   packet from its device to the peer whose `AllowedIPs` hold its destination with the longest
//!   prefix, for IPv4 and IPv6, and write to its device each peer's packets from its own networks
//!   only.
//!
//! With `--main` only the main run is made, which the seeded links of scripts/test-examples.sh use.
//! With `--long` the main run sends 20 times as many packets. The harness prints what it checked and
//! exits with 0 when every check passed and 1 otherwise.
//!
//! `wg-harness --icmp-peer DIR SECONDS [--initiate PORT]` writes `DIR/wg.conf` for a `wg` on a TUN
//! interface and answers each ICMP echo request that arrives through the tunnel with an echo reply,
//! for SECONDS seconds, printing `icmp-peer: ready` first and `icmp-peer: N replies` last. With
//! `--initiate`, `wg` listens on PORT and the harness starts the handshake.

use boringtun::noise::rate_limiter::RateLimiter;
use boringtun::noise::{Tunn, TunnResult};
use boringtun::x25519::{PublicKey, StaticSecret};
use std::collections::HashMap;
use std::net::{IpAddr, Ipv4Addr, SocketAddr, UdpSocket};
use std::os::fd::AsRawFd;
use std::os::unix::net::UnixDatagram;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// A fixed test key: the bytes `seed`, `seed + 1`, ….
fn test_key(seed: u8) -> [u8; 32] {
    let mut key = [0u8; 32];
    for (i, b) in key.iter_mut().enumerate() {
        *b = seed.wrapping_add(i as u8);
    }
    key
}

/// The standard base64 of `bytes`, with padding.
fn base64(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::new();
    for chunk in bytes.chunks(3) {
        let b = [chunk[0], *chunk.get(1).unwrap_or(&0), *chunk.get(2).unwrap_or(&0)];
        let n = (b[0] as u32) << 16 | (b[1] as u32) << 8 | b[2] as u32;
        for k in 0..4 {
            if k <= chunk.len() {
                out.push(DIGITS[(n >> (18 - 6 * k) & 63) as usize] as char);
            } else {
                out.push('=');
            }
        }
    }
    out
}

/// The keys of a test: the initiator's, the responder's and the pre-shared key.
struct Keys {
    initiator: StaticSecret,
    responder: StaticSecret,
    psk: [u8; 32],
}

impl Keys {
    fn new() -> Keys {
        Keys {
            initiator: StaticSecret::from(test_key(0x10)),
            responder: StaticSecret::from(test_key(0x50)),
            psk: test_key(0x90),
        }
    }

    /// A boringtun responder for `wg`, whose limit on handshakes per second is out of reach.
    fn tunn(&self) -> Tunn {
        self.tunn_limited(1_000_000)
    }

    /// A boringtun responder for `wg` that is under load past `limit` handshakes a second.
    fn tunn_limited(&self, limit: u64) -> Tunn {
        let public = PublicKey::from(&self.responder);
        let limiter = Arc::new(RateLimiter::new(&public, limit));
        Tunn::new(
            self.responder.clone(),
            PublicKey::from(&self.initiator),
            Some(self.psk),
            None,
            1,
            Some(limiter),
        )
        .unwrap()
    }

    /// A configuration for `wg` with the peer at `port`, and `extra` lines in `[Interface]`.
    fn config(&self, port: u16, extra: &str, peer_extra: &str) -> String {
        format!(
            "# a wg-quick file, with keys wg ignores\n[Interface]\nPrivateKey = {}\n\
             Address = 10.66.0.1/24\nDNS = 10.66.0.53\nMTU = 1420\n{extra}\n\n[Peer]\n\
             PublicKey = {}\nPresharedKey = {}\nEndpoint = 127.0.0.1:{port}\n\
             AllowedIPs = 10.66.0.0/24, fd00::/64\n{peer_extra}\n",
            base64(&self.initiator.to_bytes()),
            base64(PublicKey::from(&self.responder).as_bytes()),
            base64(&self.psk),
        )
    }
}

/// An IPv4 packet of `len` bytes from `src` numbered `id`, whose payload depends on `id`.
fn packet(src: [u8; 4], id: u32, len: usize) -> Vec<u8> {
    let mut p = vec![0u8; len];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(len as u16).to_be_bytes());
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&src);
    p[16..20].copy_from_slice(&[10, 66, 0, 1]);
    p[20..24].copy_from_slice(&id.to_le_bytes());
    for (i, b) in p.iter_mut().enumerate().skip(24) {
        *b = (id as usize).wrapping_mul(31).wrapping_add(i) as u8;
    }
    p
}

/// The number a packet of the tests carries.
fn id_of(p: &[u8]) -> u32 {
    if p.len() < 24 {
        return u32::MAX;
    }
    u32::from_le_bytes(p[20..24].try_into().unwrap())
}

/// The address of the peer inside the tunnel, which `AllowedIPs` lets send.
const ALLOWED: [u8; 4] = [10, 66, 0, 2];
/// An address outside `AllowedIPs`.
const OUTSIDE: [u8; 4] = [10, 99, 0, 1];

/// A running `wg` and the responder that speaks to it.
struct Run {
    name: &'static str,
    child: Child,
    dir: PathBuf,
    socket: UdpSocket,
    dev: UnixDatagram,
    tunn: Tunn,
    /// the time spent in boringtun's `encapsulate` and `decapsulate` of transport messages
    crypto: Duration,
    wg: Option<SocketAddr>,
    failures: Vec<String>,
    /// whether initiations are answered
    answer: bool,
    /// how many more initiations to drop
    drop_inits: usize,
    /// whether the next response is preceded by two forgeries
    forge: bool,
    /// the time and index of each initiation received
    inits: Vec<(Instant, u32)>,
    /// the counter of each keepalive received
    keepalives: Vec<(Instant, u64)>,
    /// the packets that came out of boringtun, by number
    from_wg: HashMap<u32, Vec<u8>>,
    /// the packets that came out of the device, by number, with how often each did
    from_dev: HashMap<u32, (Vec<u8>, usize)>,
    /// the responder's index of the newest session, from its response
    newest: Option<u32>,
    /// packets sealed under the keys of the session before the newest, to send once it is in use
    held: Vec<(u32, Vec<u8>)>,
    /// the packets sent through the tunnel to the device, by number
    sent_in: HashMap<u32, Vec<u8>>,
    /// the number of responses sent, or received when boringtun initiates
    responses: usize,
    /// the first transport messages of boringtun's sessions as initiator, held back
    first: Vec<Vec<u8>>,
    /// the number of transport messages received from `wg`
    transports: usize,
    /// the address boringtun is told the handshake messages come from, which a cookie is made of
    src: Option<IpAddr>,
    /// the number of cookie replies sent
    cookies: usize,
}

impl Run {
    /// Start `wg` with the configuration that `config` makes from the harness's port.
    fn start(name: &'static str, wg: &Path, keys: &Keys, config: impl Fn(u16) -> String) -> Run {
        let socket = UdpSocket::bind("127.0.0.1:0").expect("bind");
        socket.set_nonblocking(true).unwrap();
        let port = socket.local_addr().unwrap().port();
        let dir = std::env::temp_dir().join(format!("wg-harness-{}-{name}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("wg.conf");
        std::fs::write(&path, config(port)).unwrap();
        let (dev, theirs) = UnixDatagram::pair().unwrap();
        dev.set_nonblocking(true).unwrap();
        let theirs_fd = theirs.as_raw_fd();
        let stdout = std::fs::File::create(dir.join("stdout")).unwrap();
        let stderr = std::fs::File::create(dir.join("stderr")).unwrap();
        let mut command = Command::new(wg);
        command.arg("wgtest").arg(&path).stdout(stdout).stderr(stderr);
        // SAFETY: the closure runs in the child between fork and exec and calls only `dup2`
        unsafe {
            command.pre_exec(move || {
                if libc::dup2(theirs_fd, 3) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        let child = command.spawn().expect("start wg");
        drop(theirs);
        Run {
            name,
            child,
            dir,
            socket,
            dev,
            tunn: keys.tunn(),
            crypto: Duration::ZERO,
            wg: None,
            failures: Vec::new(),
            answer: true,
            drop_inits: 0,
            forge: false,
            inits: Vec::new(),
            keepalives: Vec::new(),
            from_wg: HashMap::new(),
            from_dev: HashMap::new(),
            newest: None,
            held: Vec::new(),
            sent_in: HashMap::new(),
            responses: 0,
            first: Vec::new(),
            transports: 0,
            src: None,
            cookies: 0,
        }
    }

    fn fail(&mut self, what: String) {
        println!("harness: {}: FAIL {what}", self.name);
        self.failures.push(what);
    }

    /// Send `data` to `wg`.
    fn send(&self, data: &[u8]) {
        if let Some(wg) = self.wg {
            let _ = self.socket.send_to(data, wg);
        }
    }

    /// Seal `p` under the responder's current session.
    fn seal(&mut self, p: &[u8]) -> Option<Vec<u8>> {
        let mut out = vec![0u8; p.len() + 64];
        let start = Instant::now();
        let sealed = match self.tunn.encapsulate(p, &mut out) {
            TunnResult::WriteToNetwork(m) if m[0] == 4 => Some(m.to_vec()),
            _ => None,
        };
        self.crypto += start.elapsed();
        sealed
    }

    /// Seal `p` and send it to `wg`, expecting it out of the device.
    fn send_in(&mut self, p: Vec<u8>) {
        match self.seal(&p) {
            Some(m) => {
                self.sent_in.insert(id_of(&p), p);
                self.send(&m);
            }
            None => self.fail(format!("boringtun did not seal packet {}", id_of(&p))),
        }
    }

    /// Answer the initiation `init`, or drop it.
    fn on_init(&mut self, init: &[u8]) {
        let sender = u32::from_le_bytes(init[4..8].try_into().unwrap());
        self.inits.push((Instant::now(), sender));
        if self.drop_inits > 0 {
            self.drop_inits -= 1;
            return;
        }
        if !self.answer {
            return;
        }
        // packets sealed under the session in use, to be sent once the new one is in use
        if self.newest.is_some() && self.held.is_empty() {
            for k in 0..8 {
                let p = packet(ALLOWED, 900_000 + self.responses as u32 * 100 + k, 100);
                if let Some(m) = self.seal(&p) {
                    self.held.push((id_of(&p), m));
                    self.sent_in.insert(id_of(&p), p);
                }
            }
        }
        let mut out = vec![0u8; 256];
        let resp = match self.tunn.decapsulate(self.src, init, &mut out) {
            TunnResult::WriteToNetwork(reply) if reply.len() == 64 && reply[0] == 3 => {
                let reply = reply.to_vec();
                self.cookies += 1;
                self.send(&reply);
                return;
            }
            TunnResult::WriteToNetwork(resp) if resp.len() == 92 && resp[0] == 2 => resp.to_vec(),
            other => {
                let what = format!("boringtun refused initiation {sender:#x}: {other:?}");
                self.fail(what);
                return;
            }
        };
        if self.forge {
            self.forge = false;
            let mut sealed = resp.clone();
            sealed[47] ^= 1;
            let m = mac1(PublicKey::from(&Keys::new().initiator).as_bytes(), &sealed[..60]);
            sealed[60..76].copy_from_slice(&m);
            self.send(&sealed);
            let mut maced = resp.clone();
            maced[65] ^= 0x80;
            self.send(&maced);
        }
        self.send(&resp);
        self.newest = Some(u32::from_le_bytes(resp[4..8].try_into().unwrap()));
        self.responses += 1;
        let mut again = vec![0u8; 2048];
        while let TunnResult::WriteToNetwork(_) = self.tunn.decapsulate(None, &[], &mut again) {}
    }

    /// Take the response `resp` to an initiation of boringtun's, and hold the first transport
    /// message boringtun answers it with.
    fn on_response(&mut self, resp: &[u8]) {
        let mut out = vec![0u8; 2048];
        match self.tunn.decapsulate(None, resp, &mut out) {
            TunnResult::WriteToNetwork(m) if m[0] == 4 => self.first.push(m.to_vec()),
            other => {
                let what = format!("boringtun refused a response: {other:?}");
                self.fail(what);
                return;
            }
        }
        self.responses += 1;
    }

    /// Take a datagram from `wg`.
    fn on_datagram(&mut self, d: &[u8]) {
        match d.first() {
            Some(1) if d.len() == 148 => self.on_init(d),
            Some(2) if d.len() == 92 => self.on_response(d),
            Some(4) if d.len() >= 32 => {
                self.transports += 1;
                let receiver = u32::from_le_bytes(d[4..8].try_into().unwrap());
                let counter = u64::from_le_bytes(d[8..16].try_into().unwrap());
                let mut out = vec![0u8; 2048];
                let start = Instant::now();
                let opened = self.tunn.decapsulate(None, d, &mut out);
                self.crypto += start.elapsed();
                match opened {
                    TunnResult::Done => self.keepalives.push((Instant::now(), counter)),
                    TunnResult::WriteToTunnelV4(p, _) => {
                        let p = p.to_vec();
                        if self.from_wg.insert(id_of(&p), p).is_some() {
                            self.fail(format!("packet {} came out of boringtun twice", id_of(d)));
                        }
                    }
                    other => {
                        self.fail(format!("boringtun refused a transport message: {other:?}"));
                        return;
                    }
                }
                // the newest session is in use, so the packets of the one before it are sent
                if Some(receiver) == self.newest && !self.held.is_empty() {
                    for (_, m) in std::mem::take(&mut self.held) {
                        self.send(&m);
                    }
                }
            }
            _ => self.fail(format!("wg sent a datagram of {} bytes and type {:?}", d.len(), d.first())),
        }
    }

    /// Wait up to `ms` milliseconds for a datagram or a packet, and take all that are waiting.
    fn pump(&mut self, ms: i32) {
        let mut fds = [
            libc::pollfd { fd: self.socket.as_raw_fd(), events: libc::POLLIN, revents: 0 },
            libc::pollfd { fd: self.dev.as_raw_fd(), events: libc::POLLIN, revents: 0 },
        ];
        // SAFETY: `fds` is an array of two valid `pollfd` records
        unsafe { libc::poll(fds.as_mut_ptr(), 2, ms) };
        let mut buf = vec![0u8; 4096];
        while let Ok((n, from)) = self.socket.recv_from(&mut buf) {
            self.wg = Some(from);
            let d = buf[..n].to_vec();
            self.on_datagram(&d);
        }
        while let Ok(n) = self.dev.recv(&mut buf) {
            let p = buf[..n].to_vec();
            let entry = self.from_dev.entry(id_of(&p)).or_insert((p.clone(), 0));
            entry.1 += 1;
            if entry.0 != p {
                entry.0 = p;
                entry.1 += 1000;
            }
        }
    }

    /// Pump until `done` holds or `ms` milliseconds pass: whether it held.
    fn wait(&mut self, ms: u64, done: impl Fn(&Run) -> bool) -> bool {
        let deadline = Instant::now() + Duration::from_millis(ms);
        while Instant::now() < deadline {
            if done(self) {
                return true;
            }
            if let Ok(Some(status)) = self.child.try_wait() {
                self.fail(format!("wg exited with {status}"));
                return false;
            }
            self.pump(20);
        }
        done(self)
    }

    /// Wait until the packets numbered `ids` came out of the device, each once and unchanged.
    fn expect_in(&mut self, ids: &[u32], what: &str) -> bool {
        let ok = self.wait(5000, |r| ids.iter().all(|id| r.from_dev.contains_key(id)));
        if !ok {
            let missing = ids.iter().filter(|id| !self.from_dev.contains_key(id)).count();
            self.fail(format!("{what}: {missing} of {} packets did not come out of the device", ids.len()));
            return false;
        }
        for id in ids {
            let (p, count) = self.from_dev[id].clone();
            if count != 1 || Some(&p) != self.sent_in.get(id) {
                self.fail(format!("{what}: packet {id} came out {count} times, or changed"));
                return false;
            }
        }
        true
    }

    /// Check that the packet numbered `id` never came out of the device.
    fn expect_not_in(&mut self, id: u32, what: &str) -> bool {
        if self.from_dev.contains_key(&id) {
            self.fail(format!("{what}: packet {id} came out of the device"));
            return false;
        }
        true
    }

    /// Write the packets numbered `ids` to the device and wait until each came out of boringtun
    /// unchanged.
    fn expect_out(&mut self, packets: &[Vec<u8>], what: &str) -> bool {
        for p in packets {
            let _ = self.dev.send(p);
        }
        let ids: Vec<u32> = packets.iter().map(|p| id_of(p)).collect();
        let ok = self.wait(5000, |r| ids.iter().all(|id| r.from_wg.contains_key(id)));
        if !ok {
            let missing = ids.iter().filter(|id| !self.from_wg.contains_key(id)).count();
            self.fail(format!("{what}: {missing} of {} packets did not come out of boringtun", ids.len()));
            return false;
        }
        for p in packets {
            if self.from_wg.get(&id_of(p)) != Some(p) {
                self.fail(format!("{what}: packet {} changed on the way", id_of(p)));
                return false;
            }
        }
        true
    }

    /// The lines `wg` wrote to standard output and standard error, after killing it.
    fn finish(mut self) -> (Vec<String>, String, Vec<String>) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        let out = std::fs::read_to_string(self.dir.join("stdout")).unwrap_or_default();
        let err = std::fs::read_to_string(self.dir.join("stderr")).unwrap_or_default();
        let _ = std::fs::remove_dir_all(&self.dir);
        (out.lines().map(String::from).collect(), err, self.failures)
    }
}

/// The processor time the process `pid` has used, from `/proc/PID/stat`.
fn cpu_of(pid: u32) -> Duration {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
    let fields: Vec<&str> = stat.rsplit(')').next().unwrap_or("").split_whitespace().collect();
    let ticks: u64 = fields.get(11..13).map_or(0, |f| f.iter().filter_map(|t| t.parse::<u64>().ok()).sum());
    // SAFETY: `sysconf` reads a constant of the system
    let hz = unsafe { libc::sysconf(libc::_SC_CLK_TCK) }.max(1) as u64;
    Duration::from_micros(ticks * 1_000_000 / hz)
}

/// The first MAC of a handshake message `msg`, without its two MACs, to the peer whose public key
/// is `public`.
fn mac1(public: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    use blake2::digest::consts::U16;
    use blake2::digest::{Digest, KeyInit, Mac};
    use blake2::{Blake2s256, Blake2sMac};
    let mut hasher = Blake2s256::new();
    hasher.update(b"mac1----");
    hasher.update(public);
    let key = hasher.finalize();
    let mut mac = <Blake2sMac<U16> as KeyInit>::new_from_slice(&key).unwrap();
    mac.update(msg);
    mac.finalize().into_bytes().into()
}

/// Check that the `session 00 ROLE N` lines count the sessions from 1 to `n`, all in `role`.
fn check_sessions(lines: &[String], role: char, n: usize, failures: &mut Vec<String>) {
    let expected: Vec<String> = (1..=n).map(|k| format!("session 00 {role} {k}")).collect();
    if lines != expected {
        failures.push(format!("wg wrote {lines:?}, not the {n} sessions {expected:?}"));
        println!("harness: FAIL wg wrote {lines:?}, not the sessions 1 to {n}");
    }
}

/// Malformed configurations, each with the line `wg` must name.
fn config_cases(wg: &Path, keys: &Keys) -> Vec<String> {
    let good = keys.config(51820, "", "");
    let cases: Vec<(&str, String, &str)> = vec![
        ("a key outside a section", format!("ListenPort = 1\n{good}"), "line 1 is malformed"),
        ("bad base64", good.replacen("PrivateKey = ", "PrivateKey = !", 1), "line 3 is malformed"),
        ("a line without =", good.replacen("MTU = 1420", "MTU 1420", 1), "line 6 is malformed"),
        ("an endpoint without a port", good.replacen(":51820", "", 1), "line 12 is malformed"),
        ("a network of 33 bits", good.replacen("0/24", "0/33", 1), "line 13 is malformed"),
        ("an unknown section", format!("{good}[Peers]\n"), "line 15 is malformed"),
        ("a peer without a key", format!("{good}[Peer]\n"), "lacks PrivateKey"),
        ("a short key", good.replacen("=\nAddress", "\nAddress", 1), "line 3 is malformed"),
        ("no public key", good.replacen("PublicKey", "PublicKeys", 1), "lacks PrivateKey"),
    ];
    let mut failures = Vec::new();
    let dir = std::env::temp_dir().join(format!("wg-harness-{}-configs", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (what, text, message) in cases {
        let path = dir.join("bad.conf");
        std::fs::write(&path, text).unwrap();
        let out = Command::new(wg).arg("wgtest").arg(&path).stdin(Stdio::null()).output();
        let ok = match &out {
            Ok(out) => {
                out.status.code() == Some(2)
                    && String::from_utf8_lossy(&out.stderr).contains(message)
            }
            Err(_) => false,
        };
        if !ok {
            let got = out.map(|o| (o.status, String::from_utf8_lossy(&o.stderr).to_string()));
            println!("harness: configs: FAIL {what}: wanted status 2 and {message:?}, got {got:?}");
            failures.push(what.to_string());
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    println!("harness: configs: wg refused 9 malformed configurations");
    failures
}

/// The main run: the handshake with forgeries, the window, forgeries of transport messages, and
/// traffic both ways across rekeys.
fn main_run(wg: &Path, keys: &Keys, rounds: u32) -> Vec<String> {
    let mut r = Run::start("main", wg, keys, |port| {
        keys.config(port, "MillipedeDeviceFd = 3\nMillipedeRekeyAfterMessages = 1000", "")
    });
    r.forge = true;
    let start = Instant::now();
    if !r.wait(3000, |r| !r.keepalives.is_empty()) {
        r.fail("no session started".into());
        return r.finish().2;
    }
    if r.keepalives[0].1 != 0 {
        let c = r.keepalives[0].1;
        r.fail(format!("the first message of the session carries the counter {c}"));
    }
    println!(
        "harness: main: two forged responses refused, session 1 started in {} ms",
        start.elapsed().as_millis()
    );

    // 64 packets out of order, each twice
    let sealed: Vec<(Vec<u8>, Vec<u8>)> = (0..64)
        .map(|k| {
            let p = packet(ALLOWED, 1000 + k, 60 + k as usize);
            let m = r.seal(&p).unwrap_or_default();
            (p, m)
        })
        .collect();
    for k in 0..64 {
        let (p, m) = &sealed[k * 37 % 64];
        r.sent_in.insert(id_of(p), p.clone());
        r.send(m);
        r.send(m);
    }
    for (_, m) in sealed.iter().take(8) {
        r.send(m);
    }
    let ids: Vec<u32> = (1000..1064).collect();
    if !r.expect_in(&ids, "reordered and duplicated") {
        return r.finish().2;
    }
    println!("harness: main: 64 packets out of order and each sent twice came out once each");

    // a packet older than the window, a replay, a forgery and a packet from outside AllowedIPs
    let old = packet(ALLOWED, 2000, 80);
    let old_sealed = r.seal(&old).unwrap_or_default();
    for chunk in 0..22u32 {
        let ids: Vec<u32> = (0..100).map(|k| 3000 + chunk * 100 + k).collect();
        for id in &ids {
            r.send_in(packet(ALLOWED, *id, 40));
        }
        if !r.expect_in(&ids, "newer packets") {
            return r.finish().2;
        }
    }
    r.send(&old_sealed);
    r.send(&sealed[5].1);
    let forged = packet(ALLOWED, 2001, 120);
    let mut forged_sealed = r.seal(&forged).unwrap_or_default();
    forged_sealed[16 + 60] ^= 4;
    r.send(&forged_sealed);
    r.send_in(packet(OUTSIDE, 2002, 80));
    r.sent_in.remove(&2002);
    r.send_in(packet(ALLOWED, 2003, 80));
    if !r.expect_in(&[2003], "after the refused packets") {
        return r.finish().2;
    }
    let refused = r.expect_not_in(2000, "a packet older than the window")
        && r.from_dev[&1005].1 == 1
        && r.expect_not_in(2001, "a forged message")
        && r.expect_not_in(2002, "a packet from outside AllowedIPs");
    if !refused {
        r.fail("a refused packet came out of the device".into());
        return r.finish().2;
    }
    println!(
        "harness: main: refused a packet older than the window of 2048, a replay, a forgery \
         and a packet from outside AllowedIPs"
    );

    // traffic both ways, with a rekey every 1000 messages wg sends
    let traffic = Instant::now();
    let cpu = cpu_of(r.child.id());
    let crypto = r.crypto;
    for round in 0..rounds {
        let out: Vec<Vec<u8>> = (0..16)
            .map(|k| {
                let id = 100_000 + round * 16 + k;
                packet([10, 66, 0, 1], id, 28 + ((id as usize * 97) % 1473))
            })
            .collect();
        let ins: Vec<u32> = (0..16).map(|k| 500_000 + round * 16 + k).collect();
        for id in &ins {
            r.send_in(packet(ALLOWED, *id, 28 + ((*id as usize * 89) % 1473)));
        }
        if !r.expect_out(&out, "traffic out") || !r.expect_in(&ins, "traffic in") {
            return r.finish().2;
        }
    }
    let held: Vec<u32> =
        r.sent_in.keys().copied().filter(|id| (900_000..1_000_000).contains(id)).collect();
    r.wait(2000, |r| r.held.is_empty());
    if !r.expect_in(&held, "sealed under the old keys") {
        return r.finish().2;
    }
    let elapsed = traffic.elapsed();
    let packets = rounds as u128 * 32;
    let wg_cpu = cpu_of(r.child.id()).saturating_sub(cpu);
    let bt_cpu = r.crypto - crypto;
    println!(
        "harness: main: wg used {} us of CPU a packet, and boringtun's encapsulate and \
         decapsulate {} us a packet",
        wg_cpu.as_micros() / packets.max(1),
        bt_cpu.as_micros() / packets.max(1)
    );
    println!(
        "harness: main: {} packets each way in {} ms, {} us a packet, across {} sessions; {} \
         packets sealed under the previous keys came out after their rekeys",
        rounds * 16,
        elapsed.as_millis(),
        elapsed.as_micros() / packets.max(1),
        r.responses,
        held.len()
    );
    let responses = r.responses;
    if responses < rounds as usize * 16 / 1100 {
        r.fail(format!("only {responses} sessions for {} messages", rounds * 16));
    }
    let (lines, _, mut failures) = r.finish();
    check_sessions(&lines, 'i', responses, &mut failures);
    failures
}

/// The run under load: boringtun, whose limit on handshakes is 0, answers each initiation without
/// the second MAC of its cookie with a cookie reply, and the next initiation of `wg`, with that MAC,
/// must start a session.
fn cookie_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let mut r = Run::start("cookie", wg, keys, |port| {
        keys.config(port, "MillipedeDeviceFd = 3\nMillipedeRekeyTimeout = 300", "")
    });
    r.tunn = keys.tunn_limited(0);
    r.src = Some(IpAddr::V4(Ipv4Addr::LOCALHOST));
    let start = Instant::now();
    if !r.wait(5000, |r| !r.keepalives.is_empty()) {
        let cookies = r.cookies;
        r.fail(format!("no session started, after {cookies} cookie replies"));
        return r.finish().2;
    }
    if r.cookies == 0 {
        r.fail("boringtun sent no cookie reply".into());
    } else {
        println!(
            "harness: cookie: boringtun under load sent {} cookie replies, and the initiation \
             with the cookie's MAC started a session in {} ms",
            r.cookies,
            start.elapsed().as_millis()
        );
    }
    let responses = r.responses;
    let (lines, _, mut failures) = r.finish();
    check_sessions(&lines, 'i', responses, &mut failures);
    failures
}

/// The measurement of `--bench`: 1400-byte packets each way through one session, with the CPU
/// time `wg` takes for each and that of boringtun's encapsulate and decapsulate for each.
fn bench_run(wg: &Path, keys: &Keys, rounds: u32) -> Vec<String> {
    let mut r =
        Run::start("bench", wg, keys, |port| keys.config(port, "MillipedeDeviceFd = 3", ""));
    if !r.wait(3000, |r| !r.keepalives.is_empty()) {
        r.fail("no session started".into());
        return r.finish().2;
    }
    let traffic = Instant::now();
    let cpu = cpu_of(r.child.id());
    let crypto = r.crypto;
    for round in 0..rounds {
        let out: Vec<Vec<u8>> =
            (0..16).map(|k| packet([10, 66, 0, 1], 100_000 + round * 16 + k, 1400)).collect();
        let ins: Vec<u32> = (0..16).map(|k| 500_000 + round * 16 + k).collect();
        for id in &ins {
            r.send_in(packet(ALLOWED, *id, 1400));
        }
        if !r.expect_out(&out, "traffic out") || !r.expect_in(&ins, "traffic in") {
            return r.finish().2;
        }
    }
    let packets = rounds as u128 * 32;
    let wg_cpu = cpu_of(r.child.id()).saturating_sub(cpu);
    let bt_cpu = r.crypto - crypto;
    println!(
        "harness: bench: {} packets of 1400 bytes each way in {} ms; wg used {:.1} us of CPU a \
         packet, boringtun's encapsulate and decapsulate {:.1} us",
        rounds * 16,
        traffic.elapsed().as_millis(),
        wg_cpu.as_micros() as f64 / packets as f64,
        bt_cpu.as_micros() as f64 / packets as f64
    );
    r.finish().2
}

/// The timers' run: a dropped initiation is sent again with a new index, a keepalive follows a
/// packet received after `MillipedeKeepaliveTimeout`, and none follows while nothing is received.
fn timers_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let mut r = Run::start("timers", wg, keys, |port| {
        keys.config(
            port,
            "MillipedeDeviceFd = 3\nMillipedeRekeyTimeout = 300\nMillipedeKeepaliveTimeout = 400",
            "",
        )
    });
    r.drop_inits = 1;
    if !r.wait(3000, |r| !r.keepalives.is_empty()) {
        r.fail("no session started after the dropped initiation".into());
        return r.finish().2;
    }
    let (t0, i0) = r.inits[0];
    let (t1, i1) = r.inits[1];
    let gap = t1.duration_since(t0).as_millis();
    if !(300..=900).contains(&gap) || i0 == i1 {
        r.fail(format!("the initiation was sent again after {gap} ms with index {i1:#x} for {i0:#x}"));
    } else {
        println!("harness: timers: the dropped initiation was sent again after {gap} ms, with a new index");
    }
    let before = r.keepalives.len();
    let sent = Instant::now();
    r.send_in(packet(ALLOWED, 7000, 64));
    if !r.expect_in(&[7000], "before the keepalive") {
        return r.finish().2;
    }
    r.wait(1500, |r| r.keepalives.len() > before);
    let after = r.keepalives.get(before).map(|k| k.0.duration_since(sent).as_millis());
    match after {
        Some(ms) if (350..=1200).contains(&ms) => {
            println!("harness: timers: a keepalive answered a packet after {ms} ms")
        }
        other => r.fail(format!("the keepalive for a packet came after {other:?} ms")),
    }
    let idle = r.keepalives.len();
    r.wait(1000, |_| false);
    if r.keepalives.len() != idle {
        r.fail("a keepalive was sent with nothing received".into());
    }
    r.finish().2
}

/// The persistent keepalive's run: with `PersistentKeepalive = 1`, a keepalive follows each second
/// in which nothing was sent.
fn persistent_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let mut r = Run::start("persistent", wg, keys, |port| {
        keys.config(port, "MillipedeDeviceFd = 3", "PersistentKeepalive = 1")
    });
    if !r.wait(3000, |r| !r.keepalives.is_empty()) {
        r.fail("no session started".into());
        return r.finish().2;
    }
    let first = r.keepalives.len();
    r.wait(2600, |_| false);
    let persistent = r.keepalives.len() - first;
    if !(2..=3).contains(&persistent) {
        r.fail(format!("{persistent} persistent keepalives in 2.6 seconds, for an interval of 1"));
    } else {
        println!("harness: persistent: {persistent} keepalives in 2.6 seconds, for an interval of 1");
    }
    r.finish().2
}

/// The run that gives up: no initiation is answered, so `wg` stops after the attempt's time and
/// starts again when a packet arrives on its device.
fn give_up_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let mut r = Run::start("give-up", wg, keys, |port| {
        keys.config(
            port,
            "MillipedeDeviceFd = 3\nMillipedeRekeyTimeout = 200\nMillipedeRekeyAttemptTime = 1000",
            "",
        )
    });
    r.answer = false;
    r.wait(2200, |_| false);
    let n = r.inits.len();
    let last = r.inits.last().map(|i| i.0.elapsed().as_millis()).unwrap_or(0);
    if !(3..=7).contains(&n) || last < 700 {
        r.fail(format!("{n} initiations, the last {last} ms ago, when the attempt lasts 1 second"));
    }
    let _ = r.dev.send(&packet([10, 66, 0, 1], 8000, 64));
    r.wait(1000, |r| r.inits.len() > n);
    if r.inits.len() == n {
        r.fail("a packet on the device started no new handshake".into());
    } else {
        println!(
            "harness: give-up: {n} initiations, then none for {last} ms, then a new one for a packet"
        );
    }
    r.finish().2
}

/// Start `wg` with no endpoint, listening on a free port, and have boringtun initiate to that port
/// until `wg` answers or 3 seconds pass: the run, the port and when the run started.
fn answered_run(name: &'static str, wg: &Path, keys: &Keys) -> (Run, u16, Instant) {
    let listen = UdpSocket::bind("127.0.0.1:0").and_then(|s| s.local_addr()).map(|a| a.port());
    let listen = listen.unwrap_or(51999);
    let mut r = Run::start(name, wg, keys, |port| {
        keys.config(port, &format!("MillipedeDeviceFd = 3\nListenPort = {listen}"), "")
            .replace(&format!("Endpoint = 127.0.0.1:{port}\n"), "")
    });
    r.wg = Some(SocketAddr::from(([127, 0, 0, 1], listen)));
    let mut out = vec![0u8; 256];
    let start = Instant::now();
    let mut sent = None;
    while r.responses == 0 && start.elapsed() < Duration::from_secs(3) {
        if sent.map_or(true, |t: Instant| t.elapsed() > Duration::from_millis(500)) {
            if let TunnResult::WriteToNetwork(m) = r.tunn.format_handshake_initiation(&mut out, true) {
                let m = m.to_vec();
                r.send(&m);
            }
            sent = Some(Instant::now());
        }
        r.wait(50, |r| r.responses > 0);
    }
    if r.responses == 0 {
        r.fail("wg answered no initiation on its ListenPort".into());
    }
    (r, listen, start)
}

/// The responder's run: `wg` has no endpoint and listens on `ListenPort`, boringtun initiates,
/// and `wg` must answer, send nothing in the session until boringtun's first transport message
/// arrives, and then carry packets both ways.
fn responder_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let (mut r, listen, start) = answered_run("responder", wg, keys);
    if r.responses == 0 {
        return r.finish().2;
    }
    r.wait(300, |_| false);
    if r.transports != 0 {
        r.fail(format!("wg sent {} transport messages before receiving one", r.transports));
    }
    println!(
        "harness: responder: wg answered on ListenPort {listen} in {} ms and sent nothing in the \
         session for 300 ms",
        start.elapsed().as_millis()
    );
    for m in std::mem::take(&mut r.first) {
        r.send(&m);
    }
    let ins: Vec<u32> = (0..32).collect();
    for id in &ins {
        r.send_in(packet(ALLOWED, 10_000 + id, 40 + *id as usize * 40));
    }
    let ins: Vec<u32> = ins.iter().map(|id| 10_000 + id).collect();
    let out: Vec<Vec<u8>> = (0..32).map(|k| packet([10, 66, 0, 1], 20_000 + k, 60 + k as usize * 40)).collect();
    if !r.expect_in(&ins, "to the responder") || !r.expect_out(&out, "from the responder") {
        return r.finish().2;
    }
    println!("harness: responder: 32 packets each way through the session boringtun started");
    // boringtun roams to another port, from which wg must take its endpoint
    let moved = UdpSocket::bind("127.0.0.1:0").expect("bind");
    moved.set_nonblocking(true).unwrap();
    let old = std::mem::replace(&mut r.socket, moved);
    let ins: Vec<u32> = (0..8).map(|k| 30_000 + k).collect();
    for id in &ins {
        r.send_in(packet(ALLOWED, *id, 100));
    }
    let out: Vec<Vec<u8>> = (0..8).map(|k| packet([10, 66, 0, 1], 40_000 + k, 100)).collect();
    if !r.expect_in(&ins, "after roaming") || !r.expect_out(&out, "to the new port") {
        return r.finish().2;
    }
    drop(old);
    println!("harness: responder: wg followed boringtun to a new port");
    let (lines, _, mut failures) = r.finish();
    check_sessions(&lines, 'r', 1, &mut failures);
    failures
}

/// boringtun initiates to `wg`'s ListenPort and then sends nothing, so the session `wg` answered for
/// never becomes current, and a packet is written to `wg`'s device. As the kernel's WireGuard does,
/// `wg` must keep the packet, start a handshake of its own, and send the packet in that session once
/// it holds, within 6 seconds.
fn unconfirmed_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let (mut r, _, _) = answered_run("unconfirmed", wg, keys);
    if r.responses == 0 {
        return r.finish().2;
    }
    // boringtun's first transport message, which would make the session current, is never sent
    r.first.clear();
    let p = packet([10, 66, 0, 1], 50_000, 100);
    let _ = r.dev.send(&p);
    let start = Instant::now();
    if !r.wait(6000, |r| r.from_wg.contains_key(&50_000)) {
        let what = format!(
            "a packet written while the only session was unconfirmed did not come out of \
             boringtun within 6 s; wg sent {} initiations and {} transport messages",
            r.inits.len(),
            r.transports
        );
        r.fail(what);
        return r.finish().2;
    }
    if r.from_wg.get(&50_000) != Some(&p) {
        r.fail("the packet held for a session changed on the way".into());
        return r.finish().2;
    }
    println!(
        "harness: unconfirmed: wg started a handshake for a packet and sent it after {} ms",
        start.elapsed().as_millis()
    );
    let (lines, _, mut failures) = r.finish();
    check_sessions(&lines, 'i', 1, &mut failures);
    failures
}

/// An IPv4 or IPv6 packet of `len` bytes from `src` to `dst` numbered `id`, at bytes 40 to 44.
fn packet_between(src: &[u8], dst: &[u8], id: u32, len: usize) -> Vec<u8> {
    let mut p = vec![0u8; len];
    if src.len() == 4 {
        p[0] = 0x45;
        p[2..4].copy_from_slice(&(len as u16).to_be_bytes());
        p[8] = 64;
        p[9] = 17;
        p[12..16].copy_from_slice(src);
        p[16..20].copy_from_slice(dst);
    } else {
        p[0] = 0x60;
        p[4..6].copy_from_slice(&((len - 40) as u16).to_be_bytes());
        p[6] = 17;
        p[7] = 64;
        p[8..24].copy_from_slice(src);
        p[24..40].copy_from_slice(dst);
    }
    p[40..44].copy_from_slice(&id.to_le_bytes());
    p
}

/// The IPv6 address `fd00::` with the 64-bit interface part `low`.
fn v6(low: u64) -> [u8; 16] {
    let mut a = [0u8; 16];
    a[0] = 0xfd;
    a[8..16].copy_from_slice(&low.to_be_bytes());
    a
}

/// A pair of connected Unix sockets of type `SOCK_SEQPACKET`, which keep the boundaries of the
/// packets as a datagram pair does, and which `poll` reports hung up when the other end closes.
fn seqpacket_pair() -> (UnixDatagram, UnixDatagram) {
    use std::os::fd::FromRawFd;
    let mut fds = [0i32; 2];
    // closed on exec, or `wg` would hold the harness's end open itself
    let kind = libc::SOCK_SEQPACKET | libc::SOCK_CLOEXEC;
    // SAFETY: `socketpair` writes two descriptors into the array of two
    let made = unsafe { libc::socketpair(libc::AF_UNIX, kind, 0, fds.as_mut_ptr()) };
    assert_eq!(made, 0, "socketpair");
    // SAFETY: each descriptor is new and owned by nothing else
    unsafe { (UnixDatagram::from_raw_fd(fds[0]), UnixDatagram::from_raw_fd(fds[1])) }
}

/// One of the boringtun peers of the run with several peers.
struct Side {
    tunn: Tunn,
    socket: UdpSocket,
    wg: Option<SocketAddr>,
    /// whether a session is in use
    live: bool,
    /// the numbers of the packets that came out of boringtun
    got: Vec<u32>,
}

impl Side {
    fn new(keys: &Keys, seed: u8, index: u32) -> Side {
        let secret = StaticSecret::from(test_key(seed));
        let limiter = Arc::new(RateLimiter::new(&PublicKey::from(&secret), 1_000_000));
        let tunn = Tunn::new(
            secret,
            PublicKey::from(&keys.initiator),
            Some(keys.psk),
            None,
            index,
            Some(limiter),
        )
        .unwrap();
        let socket = UdpSocket::bind("127.0.0.1:0").expect("bind");
        socket.set_nonblocking(true).unwrap();
        Side { tunn, socket, wg: None, live: false, got: Vec::new() }
    }

    /// Take every datagram waiting from `wg`.
    fn pump(&mut self) {
        let mut buf = vec![0u8; 4096];
        let mut out = vec![0u8; 4096];
        while let Ok((n, from)) = self.socket.recv_from(&mut buf) {
            self.wg = Some(from);
            match self.tunn.decapsulate(None, &buf[..n], &mut out) {
                TunnResult::WriteToNetwork(m) => {
                    let _ = self.socket.send_to(m, from);
                    let mut again = vec![0u8; 4096];
                    while let TunnResult::WriteToNetwork(m) = self.tunn.decapsulate(None, &[], &mut again) {
                        let _ = self.socket.send_to(m, from);
                    }
                }
                TunnResult::Done => self.live = true,
                TunnResult::WriteToTunnelV4(p, _) | TunnResult::WriteToTunnelV6(p, _) => {
                    self.live = true;
                    self.got.push(u32::from_le_bytes(p[40..44].try_into().unwrap()));
                }
                _ => {}
            }
        }
    }

    /// Seal `p` and send it to `wg`.
    fn send_in(&mut self, p: &[u8]) {
        let mut out = vec![0u8; 4096];
        if let (TunnResult::WriteToNetwork(m), Some(wg)) = (self.tunn.encapsulate(p, &mut out), self.wg) {
            let _ = self.socket.send_to(m, wg);
        }
    }
}

/// The run with two peers: `wg` starts a session with each, sends each packet from its device to
/// the peer whose `AllowedIPs` hold its destination with the longest prefix, for IPv4 and IPv6,
/// writes to its device the packets each peer sends from its own networks only, and exits with 0
/// when the other end of its device closes.
fn peers_run(wg: &Path, keys: &Keys) -> Vec<String> {
    let mut failures = Vec::new();
    let mut fail = |what: String| {
        println!("harness: peers: FAIL {what}");
        failures.push(what);
    };
    let mut a = Side::new(keys, 0x50, 1);
    let mut b = Side::new(keys, 0x60, 2);
    let pa = a.socket.local_addr().unwrap().port();
    let pb = b.socket.local_addr().unwrap().port();
    let dir = std::env::temp_dir().join(format!("wg-harness-{}-peers", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("wg.conf");
    let text = format!(
        "[Interface]\nPrivateKey = {}\nMillipedeDeviceFd = 3\n\n[Peer]\nPublicKey = {}\n\
         PresharedKey = {}\nEndpoint = 127.0.0.1:{pa}\nAllowedIPs = 10.66.0.0/24, fd00::/64\n\n\
         [Peer]\nPublicKey = {}\nPresharedKey = {}\nEndpoint = 127.0.0.1:{pb}\n\
         AllowedIPs = 10.66.0.128/25, fd00::8000:0:0:0/65\n",
        base64(&keys.initiator.to_bytes()),
        base64(PublicKey::from(&StaticSecret::from(test_key(0x50))).as_bytes()),
        base64(&keys.psk),
        base64(PublicKey::from(&StaticSecret::from(test_key(0x60))).as_bytes()),
        base64(&keys.psk),
    );
    std::fs::write(&path, text).unwrap();
    let (dev, theirs) = seqpacket_pair();
    dev.set_nonblocking(true).unwrap();
    let theirs_fd = theirs.as_raw_fd();
    let stdout = std::fs::File::create(dir.join("stdout")).unwrap();
    let mut command = Command::new(wg);
    command.arg("wgtest").arg(&path).stdout(stdout).stderr(Stdio::null());
    // SAFETY: the closure runs in the child between fork and exec and calls only `dup2`
    unsafe {
        command.pre_exec(move || {
            if libc::dup2(theirs_fd, 3) < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = command.spawn().expect("start wg");
    drop(theirs);
    let pump_for = |ms: u64, a: &mut Side, b: &mut Side, from_dev: &mut Vec<u32>| {
        let deadline = Instant::now() + Duration::from_millis(ms);
        let mut buf = vec![0u8; 4096];
        while Instant::now() < deadline {
            a.pump();
            b.pump();
            while let Ok(n) = dev.recv(&mut buf) {
                if n >= 44 {
                    from_dev.push(u32::from_le_bytes(buf[40..44].try_into().unwrap()));
                }
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    };
    let mut from_dev = Vec::new();
    let start = Instant::now();
    while !(a.live && b.live) && start.elapsed() < Duration::from_secs(5) {
        pump_for(50, &mut a, &mut b, &mut from_dev);
    }
    if !(a.live && b.live) {
        fail(format!("sessions with the two peers: {} and {}", a.live, b.live));
    } else {
        // out of the device, to the peer with the longest prefix
        let me4 = [10, 66, 0, 1];
        let me6 = v6(1);
        let out = [
            (packet_between(&me4, &[10, 66, 0, 5], 1, 100), 'a'),
            (packet_between(&me4, &[10, 66, 0, 200], 2, 100), 'b'),
            (packet_between(&me6, &v6(5), 3, 120), 'a'),
            (packet_between(&me6, &v6(0x8000_0000_0000_0005), 4, 120), 'b'),
            (packet_between(&me4, &[10, 99, 0, 1], 5, 100), '-'),
        ];
        for (p, _) in &out {
            let _ = dev.send(p);
        }
        pump_for(500, &mut a, &mut b, &mut from_dev);
        for (p, to) in &out {
            let id = u32::from_le_bytes(p[40..44].try_into().unwrap());
            let at = if a.got.contains(&id) { 'a' } else if b.got.contains(&id) { 'b' } else { '-' };
            if at != *to {
                fail(format!("packet {id} went to {at}, not to {to}"));
            }
        }
        // into the device, from each peer's own networks only
        a.send_in(&packet_between(&[10, 66, 0, 2], &me4, 11, 100));
        b.send_in(&packet_between(&[10, 66, 0, 130], &me4, 12, 100));
        b.send_in(&packet_between(&v6(0x8000_0000_0000_0009), &me6, 13, 120));
        b.send_in(&packet_between(&[10, 66, 0, 2], &me4, 14, 100));
        a.send_in(&packet_between(&[10, 66, 0, 130], &me4, 15, 100));
        pump_for(500, &mut a, &mut b, &mut from_dev);
        from_dev.sort();
        if from_dev != vec![11, 12, 13] {
            fail(format!("the device got the packets {from_dev:?}, not [11, 12, 13]"));
        } else {
            println!(
                "harness: peers: two sessions, packets routed by the longest prefix for IPv4 and \
                 IPv6, and each peer's packets from the other's networks refused"
            );
        }
    }
    // closing the device's other end must end wg with status 0
    drop(dev);
    let closed = Instant::now();
    let mut status = None;
    while status.is_none() && closed.elapsed() < Duration::from_secs(3) {
        status = child.try_wait().ok().flatten();
        std::thread::sleep(Duration::from_millis(10));
    }
    match status {
        Some(s) if s.code() == Some(0) => {
            println!("harness: peers: wg exited with 0 when its device was closed");
        }
        other => fail(format!("wg did not exit with 0 when its device was closed: {other:?}")),
    }
    let _ = child.kill();
    let _ = child.wait();
    let out = std::fs::read_to_string(dir.join("stdout")).unwrap_or_default();
    let mut lines: Vec<&str> = out.lines().collect();
    lines.sort();
    if lines != ["session 00 i 1", "session 01 i 1"] {
        fail(format!("wg wrote {lines:?}, not one session with each peer"));
    }
    let _ = std::fs::remove_dir_all(&dir);
    failures
}

/// Answer ICMP echo requests that arrive through the tunnel for `seconds` seconds. With
/// `initiate`, `wg` listens on that port with no endpoint for its peer, and the harness starts the
/// handshake, sending an initiation every two seconds until a response arrives.
fn icmp_peer(dir: &Path, seconds: u64, initiate: Option<u16>) -> i32 {
    let keys = Keys::new();
    let socket = UdpSocket::bind("127.0.0.1:0").expect("bind");
    socket.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    let port = socket.local_addr().unwrap().port();
    let mut text = keys.config(port, "", "").replace("10.66.0.0/24, fd00::/64", "10.66.0.0/16");
    if let Some(listen) = initiate {
        text = text
            .replace(&format!("Endpoint = 127.0.0.1:{port}\n"), "")
            .replace("[Interface]\n", &format!("[Interface]\nListenPort = {listen}\n"));
    }
    std::fs::write(dir.join("wg.conf"), text).unwrap();
    println!("icmp-peer: ready on 127.0.0.1:{port}");
    let mut tunn = keys.tunn();
    let mut replies = 0;
    let mut buf = vec![0u8; 4096];
    let mut out = vec![0u8; 4096];
    let mut to: Option<SocketAddr> = initiate.map(|p| SocketAddr::from(([127, 0, 0, 1], p)));
    let mut answered = initiate.is_none();
    let mut last_init: Option<Instant> = None;
    let deadline = Instant::now() + Duration::from_secs(seconds);
    while Instant::now() < deadline {
        if !answered && last_init.map_or(true, |t| t.elapsed() > Duration::from_secs(2)) {
            if let (TunnResult::WriteToNetwork(m), Some(dest)) =
                (tunn.format_handshake_initiation(&mut out, true), to)
            {
                let _ = socket.send_to(m, dest);
            }
            last_init = Some(Instant::now());
        }
        let Ok((n, from)) = socket.recv_from(&mut buf) else { continue };
        to = Some(from);
        if buf[0] == 2 {
            answered = true;
        }
        let reply = match tunn.decapsulate(None, &buf[..n], &mut out) {
            TunnResult::WriteToNetwork(m) => {
                let _ = socket.send_to(m, from);
                let mut again = vec![0u8; 4096];
                while let TunnResult::WriteToNetwork(m) = tunn.decapsulate(None, &[], &mut again) {
                    let _ = socket.send_to(m, from);
                }
                None
            }
            TunnResult::WriteToTunnelV4(p, _) => echo_reply(p),
            _ => None,
        };
        if let Some(reply) = reply {
            if let TunnResult::WriteToNetwork(m) = tunn.encapsulate(&reply, &mut out) {
                let _ = socket.send_to(m, from);
                replies += 1;
            }
        }
    }
    println!("icmp-peer: {replies} replies");
    0
}

/// The one's-complement checksum of `data`.
fn checksum(data: &[u8]) -> u16 {
    let mut sum = 0u32;
    for pair in data.chunks(2) {
        sum += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// The echo reply to the ICMP echo request `p`, or `None` when `p` is not one.
fn echo_reply(p: &[u8]) -> Option<Vec<u8>> {
    let header = usize::from(p.first()? & 15) * 4;
    if p.len() < header + 8 || p[9] != 1 || p[header] != 8 {
        return None;
    }
    let mut r = p.to_vec();
    r[12..16].copy_from_slice(&p[16..20]);
    r[16..20].copy_from_slice(&p[12..16]);
    r[10] = 0;
    r[11] = 0;
    let sum = checksum(&r[..header]);
    r[10..12].copy_from_slice(&sum.to_be_bytes());
    r[header] = 0;
    r[header + 2] = 0;
    r[header + 3] = 0;
    let sum = checksum(&r[header..]);
    r[header + 2..header + 4].copy_from_slice(&sum.to_be_bytes());
    Some(r)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if (args.len() == 4 || args.len() == 6) && args[1] == "--icmp-peer" {
        let seconds = args[3].parse().unwrap_or(60);
        let initiate = match args.get(4).map(String::as_str) {
            Some("--initiate") => args[5].parse().ok(),
            _ => None,
        };
        std::process::exit(icmp_peer(Path::new(&args[2]), seconds, initiate));
    }
    let (flag, wg) = match args.len() {
        2 => ("", &args[1]),
        3 => (args[1].as_str(), &args[2]),
        _ => {
            eprintln!("usage: wg-harness [--main | --long | --peers | --cookie | --bench | --unconfirmed] WG\n       wg-harness --icmp-peer DIR SECONDS [--initiate PORT]");
            std::process::exit(2);
        }
    };
    let wg = Path::new(wg);
    let keys = Keys::new();
    let mut failures = Vec::new();
    match flag {
        "--main" => failures.extend(main_run(wg, &keys, 100)),
        "--long" => failures.extend(main_run(wg, &keys, 4000)),
        "--peers" => failures.extend(peers_run(wg, &keys)),
        "--cookie" => failures.extend(cookie_run(wg, &keys)),
        "--bench" => failures.extend(bench_run(wg, &keys, 500)),
        "--unconfirmed" => failures.extend(unconfirmed_run(wg, &keys)),
        "" => {
            failures.extend(config_cases(wg, &keys));
            failures.extend(main_run(wg, &keys, 200));
            failures.extend(timers_run(wg, &keys));
            failures.extend(persistent_run(wg, &keys));
            failures.extend(give_up_run(wg, &keys));
            failures.extend(responder_run(wg, &keys));
            failures.extend(unconfirmed_run(wg, &keys));
            failures.extend(peers_run(wg, &keys));
            failures.extend(cookie_run(wg, &keys));
        }
        _ => {
            eprintln!("wg-harness: unknown flag {flag}");
            std::process::exit(2);
        }
    }
    if failures.is_empty() {
        println!("harness: every check passed");
    } else {
        println!("harness: {} checks failed", failures.len());
        std::process::exit(1);
    }
}
