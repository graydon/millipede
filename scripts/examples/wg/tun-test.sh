#!/usr/bin/env bash
# The test of the WireGuard peer `wg` of Millipede/Examples/Wg.lean on a real TUN interface, which
# scripts/test-examples.sh does not run, because it needs the capability CAP_NET_ADMIN. The script
# builds `wg` with Millipede's linker and the harness of scripts/examples/wg with cargo, starts the
# harness as the peer, `wg-harness --icmp-peer`, which writes the configuration wg0.conf and
# answers each ICMP echo request to 10.66.0.2 that arrives through the tunnel, and then starts
# `wg wg0 wg0.conf`, which makes the TUN interface wg0. It gives wg0 the address 10.66.0.1/24,
# sets it up, and runs `ping -c 20 10.66.0.2`, which must have every ping answered. It removes the
# interface and stops both programs on the way out. Without the capability, or without
# /dev/net/tun, it says why it skips and exits with 0.
#
# From a fresh clone, in a Linux container or machine with Lean's toolchain (elan), cargo, gcc,
# iproute2 and ping, as root or with CAP_NET_ADMIN:
#
#   docker run --rm -it --cap-add NET_ADMIN --device /dev/net/tun -v "$PWD":/src -w /src IMAGE
#   lake exe cache get || true          # when the project offers a cache; otherwise lake builds
#   bash scripts/examples/wg/tun-test.sh
#
# The script prints `tun-test: 20 of 20 pings answered` and exits with 0 when the test passes, and
# exits with 1 and the logs of both programs when it fails.
set -u
cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
wg_pid=
peer_pid=
cleanup() {
  [ -n "$wg_pid" ] && kill "$wg_pid" 2>/dev/null
  [ -n "$peer_pid" ] && kill "$peer_pid" 2>/dev/null
  ip link del wg0 2>/dev/null
  rm -rf "$work"
}
trap cleanup EXIT
fail() {
  echo "tun-test: $1"
  for log in "$work/wg.log" "$work/peer.log"; do
    [ -s "$log" ] && { echo "--- $log"; cat "$log"; }
  done
  exit 1
}

if [ ! -c /dev/net/tun ]; then
  echo "tun-test: skipped, because /dev/net/tun is missing (run the container with --device /dev/net/tun)"
  exit 0
fi
if ! ip tuntap add dev mptun0 mode tun 2>/dev/null; then
  echo "tun-test: skipped, because this process cannot make a TUN interface (it needs CAP_NET_ADMIN)"
  exit 0
fi
ip tuntap del dev mptun0 mode tun
[ -d "$HOME/.cargo/bin" ] && PATH="$HOME/.cargo/bin:$PATH"
for tool in lake cargo gcc ping; do
  command -v "$tool" >/dev/null || fail "$tool is not on the PATH"
done

lake build Millipede.Examples.Wg >"$work/build.log" 2>&1 || fail "lake build failed: $(tail -5 "$work/build.log")"
gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables -fcf-protection=none \
  -c -o "$work/sys.o" scripts/examples/sys.c || fail "gcc failed on sys.c"
printf 'import Millipede.Examples.Wg\nmp build Millipede.Examples.Wg.wg "%s" c ["%s"]\n' \
  "$work/wg" "$work/sys.o" >"$work/build.lean"
lake env lean "$work/build.lean" >"$work/link.log" 2>&1 || fail "the link failed: $(cat "$work/link.log")"
target=${XDG_CACHE_HOME:-$HOME/.cache}/millipede/wg-harness
CARGO_TARGET_DIR=$target cargo build -q --release --locked \
  --manifest-path scripts/examples/wg/Cargo.toml >"$work/cargo.log" 2>&1 \
  || fail "cargo failed: $(tail -5 "$work/cargo.log")"

"$target/release/wg-harness" --icmp-peer "$work" 60 >"$work/peer.log" 2>&1 &
peer_pid=$!
for _ in $(seq 50); do
  grep -q ready "$work/peer.log" 2>/dev/null && break
  sleep 0.1
done
[ -s "$work/wg0.conf" ] || fail "the harness wrote no configuration"
"$work/wg" wg0 "$work/wg0.conf" >"$work/wg.log" 2>&1 &
wg_pid=$!
for _ in $(seq 50); do
  ip link show wg0 >/dev/null 2>&1 && break
  sleep 0.1
done
ip link show wg0 >/dev/null 2>&1 || fail "wg made no interface wg0"
ip addr add 10.66.0.1/24 dev wg0 || fail "ip addr add failed"
ip link set wg0 up || fail "ip link set up failed"
answered=$(ping -c 20 -i 0.2 -W 2 10.66.0.2 | sed -n 's/.* \([0-9]*\) received.*/\1/p')
kill -0 "$wg_pid" 2>/dev/null || fail "wg exited"
[ "${answered:-0}" = 20 ] || fail "${answered:-0} of 20 pings answered"
echo "tun-test: 20 of 20 pings answered"
