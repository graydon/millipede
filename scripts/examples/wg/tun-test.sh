#!/usr/bin/env bash
# The test of the WireGuard peer `wg` of Millipede/Examples/Wg/Wg.lean on real TUN interfaces, which
# scripts/test-examples.sh does not run, because it needs the capability CAP_NET_ADMIN. It is safe
# to run on a desktop with sudo: it touches only the interfaces it creates, named mpwg0, mpwg1 and
# so on, refuses to start when one of them already exists, refuses a test network that is already
# routed, and builds as the user who ran sudo, so it leaves no file owned by root in the checkout or
# the user's home.
#
# The script builds `wg` with Millipede's linker and the harness of scripts/examples/wg with cargo,
# then runs these cases, each on interfaces of its own:
#
# - initiator: the harness plays a boringtun peer, `wg-harness --icmp-peer`, which writes the
#   configuration and answers each ICMP echo request to 10.66.0.2 that arrives through the tunnel;
#   `wg mpwg0` makes the interface and starts the handshake, and pings of 56 bytes and of the whole
#   MTU of 1420 must all be answered, and `wg` must exit with 0 when the interface is deleted;
# - responder: the same with `--initiate PORT`, where the harness starts the handshake to `wg`'s
#   ListenPort and `wg mpwg1` only answers, on 10.66.1.0/24, and the pings start once `wg` has
#   written that its session started;
# - against another implementation, when the tools exist: `wg` in one network namespace and the
#   kernel's `wireguard` module or `wireguard-go` in another, joined by a pair of veth interfaces,
#   configured with the `wg` tool of wireguard-tools, with pings across 10.66.2.0/24.
#
# Each case prints PASS, FAIL or SKIP with its reason, and the script ends with a summary. A case
# whose tool is missing is skipped. With `--soak N` each ping runs for N seconds instead, so that a
# run of 200 crosses the real timers' rekey at 120 seconds and the keys' limit at 180 seconds.
#
# On a desktop, from the checkout, with Lean's toolchain (elan), cargo, gcc, iproute2 and ping in the
# user's PATH:
#
#   sudo bash scripts/examples/wg/tun-test.sh [--soak N]
#
# In a container, as root, from a fresh clone:
#
#   docker run --rm -it --cap-add NET_ADMIN --device /dev/net/tun -v "$PWD":/src -w /src IMAGE
#   lake exe cache get || true          # when the project offers a cache; otherwise lake builds
#   bash scripts/examples/wg/tun-test.sh [--soak N]
#
# The script exits with 0 when no case failed, printing the summary, and with 1 otherwise, printing
# the directory that keeps the logs of the failed cases. Without the capability, or without
# /dev/net/tun, it says why it skips and exits with 0.
set -u
cd "$(dirname "$0")/../../.."
soak=0
while [ $# -gt 0 ]; do
  case "$1" in
    --soak) soak=${2:?--soak takes a number of seconds}; shift 2 ;;
    *) echo "usage: tun-test.sh [--soak SECONDS]"; exit 2 ;;
  esac
done

# Build steps run as the user who ran sudo, with that user's tools, so that no file in the checkout
# or the user's home is owned by root.
user_home=$HOME
if [ "$(id -u)" = 0 ] && [ -n "${SUDO_USER:-}" ]; then
  user_home=$(getent passwd "$SUDO_USER" | cut -d: -f6)
  PATH="$user_home/.elan/bin:$user_home/.cargo/bin:$PATH"
fi
[ -d "$user_home/.cargo/bin" ] && PATH="$user_home/.cargo/bin:$PATH"
[ -d "$user_home/.elan/bin" ] && PATH="$user_home/.elan/bin:$PATH"
export PATH
as_user() {
  if [ "$(id -u)" = 0 ] && [ -n "${SUDO_USER:-}" ]; then
    sudo -u "$SUDO_USER" -H env PATH="$PATH" "$@"
  else
    "$@"
  fi
}

work=$(as_user mktemp -d)
created=()
namespaces=()
pids=()
keep=0
cleanup() {
  for pid in "${pids[@]}"; do kill "$pid" 2>/dev/null; done
  for link in "${created[@]}"; do ip link del "$link" 2>/dev/null; done
  for ns in "${namespaces[@]}"; do ip netns del "$ns" 2>/dev/null; done
  if [ "$keep" = 0 ]; then rm -rf "$work"; else echo "tun-test: the logs are in $work"; fi
}
trap cleanup EXIT

# Make the TUN interface or veth name `$1` only if no interface has that name, and record it.
claim() {
  if ip link show "$1" >/dev/null 2>&1; then
    echo "tun-test: an interface $1 already exists, which this script did not make; remove it first"
    exit 1
  fi
  created+=("$1")
}

if [ ! -c /dev/net/tun ]; then
  echo "tun-test: skipped, because /dev/net/tun is missing (run the container with --device /dev/net/tun)"
  exit 0
fi
claim mptun0
if ! ip tuntap add dev mptun0 mode tun 2>/dev/null; then
  echo "tun-test: skipped, because this process cannot make a TUN interface (it needs CAP_NET_ADMIN)"
  exit 0
fi
ip tuntap del dev mptun0 mode tun
for net in 10.66.0.0/24 10.66.1.0/24; do
  if [ -n "$(ip -4 route show "$net")" ] || [ -n "$(ip -4 route show match "${net%/*}" | grep -v '^default')" ]; then
    echo "tun-test: $net is already routed on this machine, so the test would disturb it; stopping"
    exit 1
  fi
done
for tool in lake cargo gcc ping ip; do
  command -v "$tool" >/dev/null || { echo "tun-test: $tool is not on the PATH"; exit 1; }
done

echo "tun-test: building wg and the harness as ${SUDO_USER:-$(id -un)}"
as_user lake build Millipede.Examples.Wg.Wg >"$work/build.log" 2>&1 \
  || { keep=1; echo "tun-test: lake build failed: $(tail -5 "$work/build.log")"; exit 1; }
as_user gcc -O1 -ffreestanding -fno-stack-protector -fno-asynchronous-unwind-tables \
  -fcf-protection=none -c -o "$work/sys.o" scripts/examples/sys.c \
  || { keep=1; echo "tun-test: gcc failed on sys.c"; exit 1; }
as_user sh -c 'printf "import Millipede.Examples.Wg.Wg\nmp build Millipede.Examples.Wg.wg \"%s\" c [\"%s\"]\n" "$1/mpwg" "$1/sys.o" >"$1/build.lean"' sh "$work"
as_user lake env lean "$work/build.lean" >"$work/link.log" 2>&1 \
  || { keep=1; echo "tun-test: the link failed: $(cat "$work/link.log")"; exit 1; }
# one build directory per checkout, as scripts/test-examples.sh keeps, so a worktree never runs
# another worktree's harness
target=${XDG_CACHE_HOME:-$user_home/.cache}/millipede/wg-harness-$(pwd -P | cksum | cut -d' ' -f1)
as_user env CARGO_TARGET_DIR="$target" cargo build -q --release --locked \
  --manifest-path scripts/examples/wg/Cargo.toml >"$work/cargo.log" 2>&1 \
  || { keep=1; echo "tun-test: cargo failed: $(tail -5 "$work/cargo.log")"; exit 1; }
harness=$target/release/wg-harness
wg=$work/mpwg

results=()
record() {
  results+=("$1: $2")
  echo "tun-test: $1: $2"
  case "$2" in FAIL*) keep=1 ;; esac
}

# Ping `$2` from the namespace `$1` (or the host when it is empty) with `$3`-byte payloads and the
# flags `$4`: the number of replies, over `$soak` seconds or 10 pings.
pings() {
  local ns=$1 dest=$2 size=$3 flags=$4 count=10 deadline=""
  [ "$soak" -gt 0 ] && { count=$((soak * 5)); deadline="-w $((soak + 5))"; }
  local run=()
  [ -n "$ns" ] && run=(ip netns exec "$ns")
  # shellcheck disable=SC2086
  "${run[@]}" ping -c "$count" -i 0.2 -W 2 $deadline -s "$size" $flags "$dest" 2>&1 \
    | sed -n 's/.* \([0-9]*\) received.*/\1/p'
}

# Run the harness as a peer answering pings in `$1` with the extra flags `$2`, and `wg` on the
# interface `$3` with address `$4`/24; ping `$5`, small and at the MTU. The case's name is `$6`.
icmp_case() {
  local dir=$work/$6 iface=$3 address=$4 dest=$5 name=$6
  mkdir -p "$dir"
  claim "$iface"
  local seconds=$((60 + 2 * soak))
  # shellcheck disable=SC2086
  "$harness" --icmp-peer "$dir" "$seconds" $2 >"$dir/peer.log" 2>&1 &
  pids+=($!)
  for _ in $(seq 50); do grep -q ready "$dir/peer.log" 2>/dev/null && break; sleep 0.1; done
  [ -s "$dir/wg.conf" ] || { record "$name" "FAIL, the harness wrote no configuration (logs in $dir)"; return; }
  "$wg" "$iface" "$dir/wg.conf" >"$dir/wg.log" 2>&1 &
  local wg_pid=$!
  pids+=("$wg_pid")
  for _ in $(seq 50); do ip link show "$iface" >/dev/null 2>&1 && break; sleep 0.1; done
  ip link show "$iface" >/dev/null 2>&1 || { record "$name" "FAIL, wg made no interface $iface (logs in $dir)"; return; }
  ip addr add "$address/24" dev "$iface" && ip link set "$iface" mtu 1420 up \
    || { record "$name" "FAIL, ip could not set $iface up"; return; }
  # A responder has no endpoint until the harness's initiation arrives, which it resends every 2
  # seconds, so a ping before then has nowhere to go: `wg` keeps only the latest packet, where the
  # kernel keeps 128. The pings start once the session has, or after 5 seconds.
  if [ -n "$2" ]; then
    for _ in $(seq 50); do grep -q '^session' "$dir/wg.log" 2>/dev/null && break; sleep 0.1; done
  fi
  local small big total
  small=$(pings "" "$dest" 56 "")
  big=$(pings "" "$dest" 1392 "-M do")
  total=10
  [ "$soak" -gt 0 ] && total=$((soak * 5))
  kill -0 "$wg_pid" 2>/dev/null || { record "$name" "FAIL, wg exited (logs in $dir)"; return; }
  if [ "${small:-0}" != "$total" ] || [ "${big:-0}" != "$total" ]; then
    record "$name" "FAIL, ${small:-0} of $total small and ${big:-0} of $total MTU-sized pings answered (logs in $dir)"
    return
  fi
  # deleting the interface closes the device, on which wg must exit with 0
  ip link del "$iface" 2>/dev/null
  for _ in $(seq 30); do kill -0 "$wg_pid" 2>/dev/null || break; sleep 0.1; done
  if kill -0 "$wg_pid" 2>/dev/null; then
    record "$name" "FAIL, wg still ran 3 seconds after $iface was deleted (logs in $dir)"
    return
  fi
  wait "$wg_pid"
  local status=$?
  if [ "$status" != 0 ]; then
    record "$name" "FAIL, wg exited with $status when $iface was deleted (logs in $dir)"
    return
  fi
  record "$name" "PASS, $small of $total small pings and $big of $total pings of 1420 bytes answered, and wg exited with 0 when $iface was deleted"
}

icmp_case initiator "" mpwg0 10.66.0.1 10.66.0.2 initiator
port=$((40000 + $$ % 20000))
icmp_case responder "--initiate $port" mpwg1 10.66.1.1 10.66.1.2 responder

# Against the kernel's WireGuard or wireguard-go, in two network namespaces joined by veth.
other_case() {
  local name=interop dir=$work/interop
  mkdir -p "$dir"
  if ! command -v wg >/dev/null; then record "$name" "SKIP, the wg tool of wireguard-tools is missing"; return; fi
  local a=mpwg-a-$$ b=mpwg-b-$$
  if ! ip netns add "$a" 2>/dev/null; then record "$name" "SKIP, ip netns does not work here"; return; fi
  namespaces+=("$a")
  ip netns add "$b" || { record "$name" "SKIP, ip netns does not work here"; return; }
  namespaces+=("$b")
  ip -n "$a" link set lo up && ip -n "$b" link set lo up
  claim mpwg2
  claim mpwg3
  ip link add mpwg2 type veth peer name mpwg3 || { record "$name" "SKIP, veth interfaces cannot be made"; return; }
  ip link set mpwg2 netns "$a" && ip link set mpwg3 netns "$b"
  ip -n "$a" addr add 10.67.0.1/24 dev mpwg2 && ip -n "$a" link set mpwg2 up
  ip -n "$b" addr add 10.67.0.2/24 dev mpwg3 && ip -n "$b" link set mpwg3 up
  local other=""
  if ip -n "$b" link add mpwg5 type wireguard 2>/dev/null; then
    other="the kernel's wireguard"
  elif command -v wireguard-go >/dev/null && ip netns exec "$b" wireguard-go mpwg5 >"$dir/wireguard-go.log" 2>&1; then
    other=wireguard-go
  else
    record "$name" "SKIP, neither the kernel's wireguard module nor wireguard-go is available"; return
  fi
  local ours theirs psk
  ours=$(wg genkey) theirs=$(wg genkey) psk=$(wg genpsk)
  printf '%s\n' "$theirs" >"$dir/theirs.key"
  printf '%s\n' "$psk" >"$dir/psk"
  ip netns exec "$b" wg set mpwg5 listen-port 51821 private-key "$dir/theirs.key" \
    peer "$(printf '%s' "$ours" | wg pubkey)" preshared-key "$dir/psk" allowed-ips 10.66.2.1/32 \
    endpoint 10.67.0.1:51820 || { record "$name" "FAIL, wg set failed on $other"; return; }
  ip -n "$b" addr add 10.66.2.2/24 dev mpwg5 && ip -n "$b" link set mpwg5 mtu 1420 up
  cat >"$dir/wg.conf" <<EOF
[Interface]
PrivateKey = $ours
ListenPort = 51820

[Peer]
PublicKey = $(printf '%s' "$theirs" | wg pubkey)
PresharedKey = $psk
Endpoint = 10.67.0.2:51821
AllowedIPs = 10.66.2.2/32
EOF
  ip netns exec "$a" "$wg" mpwg4 "$dir/wg.conf" >"$dir/wg.log" 2>&1 &
  pids+=($!)
  for _ in $(seq 50); do ip -n "$a" link show mpwg4 >/dev/null 2>&1 && break; sleep 0.1; done
  ip -n "$a" addr add 10.66.2.1/24 dev mpwg4 && ip -n "$a" link set mpwg4 mtu 1420 up \
    || { record "$name" "FAIL, wg made no interface mpwg4 (logs in $dir)"; return; }
  local small big total=10
  [ "$soak" -gt 0 ] && total=$((soak * 5))
  small=$(pings "$a" 10.66.2.2 56 "")
  big=$(pings "$a" 10.66.2.2 1392 "-M do")
  if [ "${small:-0}" = "$total" ] && [ "${big:-0}" = "$total" ]; then
    record "$name" "PASS against $other, $small of $total small and $big of $total MTU-sized pings answered"
  else
    record "$name" "FAIL against $other, ${small:-0} of $total small and ${big:-0} of $total MTU-sized pings answered (logs in $dir)"
  fi
}
other_case

echo "tun-test: summary"
failed=0
for line in "${results[@]}"; do
  echo "  $line"
  case "$line" in *": FAIL"*) failed=1 ;; esac
done
exit "$failed"
