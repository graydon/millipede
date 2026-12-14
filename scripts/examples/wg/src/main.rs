//! The test of the WireGuard peer `wg` of Millipede/Examples/Wg.lean against boringtun, run by
//! scripts/test-examples.sh as `wg-harness WG`.
//!
//! The harness binds a UDP socket on 127.0.0.1, writes the configuration of `wg` to a file, and
//! starts `WG CONFIG`. The configuration is the harness's port, big-endian, followed by the
//! initiator's static private key, the responder's static public key and the pre-shared key, which
//! are fixed test keys. The harness plays the responder with boringtun's `noise::Tunn`:
//!
//! - it gives the initiation `wg` sends to `Tunn::decapsulate`, which must accept it and answer
//!   with a response;
//! - before the response it sends two forgeries, one with a byte of the sealed empty message
//!   changed and its MAC made again, and one with a byte of the MAC changed;
//! - it gives each transport message `wg` sends to `decapsulate`, checks that its counter is the
//!   number of messages before it, and sends the IPv4 packet it carries back through
//!   `Tunn::encapsulate`;
//! - before some echoes it sends a replay of the previous echo, an echo with a byte of its
//!   ciphertext changed, or one with a byte of its tag changed.
//!
//! `wg` must decrypt each echo, find it equal to the packet it sent, and refuse every forgery and
//! replay, so it must exit with status 0 after printing `wg: 20 echoed, N rejected`, where N is
//! the number of forgeries and replays. The harness prints what it accepted and rejected, and
//! exits with 0 when every check passed and 1 otherwise.

use blake2::digest::consts::U16;
use blake2::digest::{Digest, KeyInit, Mac};
use blake2::{Blake2s256, Blake2sMac};
use boringtun::noise::{Tunn, TunnResult};
use boringtun::x25519::{PublicKey, StaticSecret};
use std::io::Read;
use std::net::{SocketAddr, UdpSocket};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

/// The number of transport messages `wg` sends.
const PACKETS: u64 = 20;

/// A fixed test key: the bytes `seed`, `seed + 1`, ….
fn test_key(seed: u8) -> [u8; 32] {
    let mut key = [0u8; 32];
    for (i, b) in key.iter_mut().enumerate() {
        *b = seed.wrapping_add(i as u8);
    }
    key
}

/// The first MAC of a handshake message `msg`, without its two MACs, to the peer whose public key
/// is `public`.
fn mac1(public: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    let mut hasher = Blake2s256::new();
    hasher.update(b"mac1----");
    hasher.update(public);
    let key = hasher.finalize();
    let mut mac = <Blake2sMac<U16> as KeyInit>::new_from_slice(&key).unwrap();
    mac.update(msg);
    mac.finalize().into_bytes().into()
}

/// The running test: the socket, the child, boringtun's tunnel, and the failures so far.
struct Harness {
    socket: UdpSocket,
    child: Child,
    tunn: Tunn,
    peer: Option<SocketAddr>,
    failures: Vec<String>,
}

impl Harness {
    /// The next datagram `wg` sends, or `None` after ten seconds or once `wg` has exited.
    fn receive(&mut self) -> Option<Vec<u8>> {
        let mut buf = [0u8; 2048];
        let deadline = Instant::now() + Duration::from_secs(10);
        while Instant::now() < deadline {
            if let Ok((n, from)) = self.socket.recv_from(&mut buf) {
                self.peer = Some(from);
                return Some(buf[..n].to_vec());
            }
            if let Ok(Some(_)) = self.child.try_wait() {
                return None;
            }
        }
        None
    }

    /// Send `data` to `wg`.
    fn send(&self, data: &[u8]) {
        if let Some(peer) = self.peer {
            let _ = self.socket.send_to(data, peer);
        }
    }

    fn fail(&mut self, what: String) {
        println!("harness: FAIL {what}");
        self.failures.push(what);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 2 {
        eprintln!("usage: wg-harness WG");
        std::process::exit(2);
    }
    let initiator = StaticSecret::from(test_key(0x10));
    let responder = StaticSecret::from(test_key(0x50));
    let psk = test_key(0x90);
    let initiator_public = PublicKey::from(&initiator);
    let responder_public = PublicKey::from(&responder);

    let socket = UdpSocket::bind("127.0.0.1:0").expect("bind");
    socket.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    let port = socket.local_addr().unwrap().port();
    let dir = std::env::temp_dir().join(format!("wg-harness-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let config = dir.join("wg.conf");
    let mut bytes = port.to_be_bytes().to_vec();
    bytes.extend_from_slice(&initiator.to_bytes());
    bytes.extend_from_slice(responder_public.as_bytes());
    bytes.extend_from_slice(&psk);
    std::fs::write(&config, &bytes).unwrap();

    let start = Instant::now();
    let child = Command::new(&args[1])
        .arg(&config)
        .stdout(Stdio::piped())
        .spawn()
        .expect("start wg");
    let tunn = Tunn::new(responder, initiator_public, Some(psk), None, 1, None).unwrap();
    let mut h = Harness { socket, child, tunn, peer: None, failures: Vec::new() };
    let mut injected = 0u64;
    let mut out = [0u8; 2048];

    // The handshake: boringtun must accept the initiation, and `wg` must refuse two forgeries of
    // the response before it takes the true one.
    let mut handshake = None;
    match h.receive() {
        None => h.fail("no initiation".into()),
        Some(init) => match h.tunn.decapsulate(None, &init, &mut out) {
            TunnResult::WriteToNetwork(resp) if resp.len() == 92 && resp[0] == 2 => {
                println!("harness: boringtun accepted the initiation of {} bytes", init.len());
                let resp = resp.to_vec();
                let mut sealed = resp.clone();
                sealed[47] ^= 1;
                let m = mac1(initiator_public.as_bytes(), &sealed[..60]);
                sealed[60..76].copy_from_slice(&m);
                h.send(&sealed);
                let mut maced = resp.clone();
                maced[65] ^= 0x80;
                h.send(&maced);
                injected += 2;
                h.send(&resp);
                handshake = Some(start.elapsed());
            }
            other => h.fail(format!("boringtun refused the initiation: {other:?}")),
        },
    }

    // The transport: each message is decrypted, checked and echoed, with forgeries and replays
    // sent before some echoes.
    let mut previous: Option<Vec<u8>> = None;
    let mut echoed = 0;
    if handshake.is_some() {
        for k in 0..PACKETS {
            let Some(msg) = h.receive() else {
                h.fail(format!("no transport message {k}"));
                break;
            };
            if msg.len() < 32 || msg[0] != 4 {
                h.fail(format!("message {k} is not a transport message"));
                break;
            }
            let counter = u64::from_le_bytes(msg[8..16].try_into().unwrap());
            if counter != k {
                h.fail(format!("message {k} carries the counter {counter}"));
            }
            let packet = match h.tunn.decapsulate(None, &msg, &mut out) {
                TunnResult::WriteToTunnelV4(packet, _) => packet.to_vec(),
                other => {
                    h.fail(format!("boringtun refused transport message {k}: {other:?}"));
                    break;
                }
            };
            let echo = match h.tunn.encapsulate(&packet, &mut out) {
                TunnResult::WriteToNetwork(echo) => echo.to_vec(),
                other => {
                    h.fail(format!("boringtun did not seal echo {k}: {other:?}"));
                    break;
                }
            };
            if let Some(old) = &previous {
                h.send(old);
                injected += 1;
            }
            if k == 2 {
                let mut forged = echo.clone();
                forged[20] ^= 4;
                h.send(&forged);
                injected += 1;
            }
            if k == 5 {
                let mut forged = echo.clone();
                let last = forged.len() - 1;
                forged[last] ^= 1;
                h.send(&forged);
                injected += 1;
            }
            h.send(&echo);
            previous = Some(echo);
            echoed += 1;
        }
    }
    println!("harness: boringtun accepted {echoed} transport messages and sealed their echoes");

    // `wg` must exit with 0 and report every echo and every refusal. After a failure it waits for
    // a datagram that will not come, so it is given only a moment.
    let grace = if h.failures.is_empty() { 20 } else { 1 };
    let deadline = Instant::now() + Duration::from_secs(grace);
    let status = loop {
        match h.child.try_wait() {
            Ok(Some(status)) => break Some(status),
            _ if Instant::now() > deadline => break None,
            _ => std::thread::sleep(Duration::from_millis(10)),
        }
    };
    let total = start.elapsed();
    // a `wg` that has not exited is killed first, so that its output ends
    if status.is_none() {
        let _ = h.child.kill();
        let _ = h.child.wait();
    }
    let mut report = String::new();
    if let Some(mut stdout) = h.child.stdout.take() {
        let _ = stdout.read_to_string(&mut report);
    }
    print!("{report}");
    match status {
        None => h.fail("wg did not exit".into()),
        Some(status) if !status.success() => h.fail(format!("wg exited with {status}")),
        Some(_) => {}
    }
    let expected = format!("wg: {PACKETS} echoed, {injected} rejected\n");
    if report != expected {
        h.fail(format!("wg reported {report:?}, not {expected:?}"));
    }
    if let Some(handshake) = handshake {
        println!(
            "harness: handshake {} ms, whole run {} ms",
            handshake.as_millis(),
            total.as_millis()
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    if h.failures.is_empty() {
        println!("harness: every check passed");
    } else {
        std::process::exit(1);
    }
}
