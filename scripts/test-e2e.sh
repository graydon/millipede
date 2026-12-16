#!/usr/bin/env bash
# The end-to-end test across all five targets (`x86_64-linux`, `aarch64-linux`, `riscv64-linux`,
# `arm64-macos`, `x86_64-windows`). For each target, `millipede-e2e` builds each example program of
# Millipede/Tests/E2EPrograms.lean: each Core module is compiled on its own by Driver.compileUnit
# against the declarations of the modules before it, and the units are linked by Millipede's linker
# with Link.linkUnits. One program, `multi`, has three modules. This script links each program's
# relocatable objects with `millipede-link` too, and with the platform's GNU linker when present,
# checks `file` output and that the ledger names an entry code, checks that `millipede-link` refuses
# objects out of order, and runs every executable on the host, under qemu-aarch64, under
# qemu-riscv64, or under wine when 64-bit wine runs here, comparing exit status and standard output
# with the source behaviour.
set -u
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'WINEPREFIX="$work/wine" wineserver -k >/dev/null 2>&1 || true; rm -rf "$work" 2>/dev/null || true' EXIT
lake build millipede-e2e millipede-link >/dev/null 2>&1 \
  || { lake build millipede-e2e millipede-link 2>&1 | grep -E 'error' | head; exit 1; }
e2e=.lake/build/bin/millipede-e2e
linker=.lake/build/bin/millipede-link
qemu_a64=$(command -v qemu-aarch64 || echo /usr/bin/qemu-aarch64)
qemu_rv64=$(command -v qemu-riscv64 || echo /usr/bin/qemu-riscv64)
failures=0

# Probe whether wine runs 64-bit PE executables concurrently while the other targets run.
if command -v wine >/dev/null; then
  mkdir -p "$work/xdg" && chmod 700 "$work/xdg"
  export WINEPREFIX="$work/wine" XDG_RUNTIME_DIR="$work/xdg" WINEDEBUG=-all \
    WINEDLLOVERRIDES="mscoree,mshtml=;winemenubuilder.exe=d"
  unset DISPLAY WAYLAND_DISPLAY
  (
    probe=0
    timeout 30 wine cmd /c exit 42 >/dev/null 2>&1 || probe=$?
    [ "$probe" -eq 42 ] && echo yes >"$work/wine_ok" || echo no >"$work/wine_ok"
  ) &
  wine_probe_pid=$!
else
  echo no >"$work/wine_ok"
  wine_probe_pid=""
fi

check_target() {
  local target=$1 file_re=$2 ledger_re=$3 runner=${4:-}
  local dir="$work/$target"
  mkdir -p "$dir"
  if ! "$e2e" "$dir" "$target"; then
    failures=$((failures + 1))
    return
  fi
  for expect in "$dir"/*.expect; do
    [ -e "$expect" ] || continue
    local name objects link_exe executables="" executable got
    name=$(basename "$expect" .expect)
    objects=$(ls "$dir/$name".*.o | sort -t. -k2 -n)
    link_exe="$name.link"
    [ "$target" = x86_64-windows ] && link_exe="$name.link.exe"
    if "$linker" -o "$dir/$link_exe" $objects; then
      executables="$name $link_exe"
    else
      echo "test-e2e: millipede-link could not link $target/$name"
      failures=$((failures + 1))
      executables="$name"
    fi
    case "$target" in
      x86_64-linux)
        if gcc -nostdlib -static -o "$dir/$name.gcc" $objects; then
          executables="$executables $name.gcc"
        else
          echo "test-e2e: gcc could not link the objects of $target/$name"
          failures=$((failures + 1))
        fi
        ;;
      aarch64-linux)
        if command -v aarch64-linux-gnu-gcc >/dev/null; then
          if aarch64-linux-gnu-gcc -nostdlib -static -o "$dir/$name.gcc" $objects; then
            executables="$executables $name.gcc"
          else
            echo "test-e2e: aarch64-linux-gnu-gcc could not link $target/$name"
            failures=$((failures + 1))
          fi
        fi
        ;;
      riscv64-linux)
        if command -v riscv64-linux-gnu-ld >/dev/null; then
          if riscv64-linux-gnu-ld -static -e _start -o "$dir/$name.gnu" $objects; then
            executables="$executables $name.gnu"
          else
            echo "test-e2e: riscv64-linux-gnu-ld could not link $target/$name"
            failures=$((failures + 1))
          fi
        fi
        ;;
    esac
    if ! grep -qE "$ledger_re" "$dir/$name.ledger"; then
      echo "test-e2e: the ledger of $target/$name does not name the entry code"
      failures=$((failures + 1))
    fi
    for executable in "$name" "$link_exe"; do
      [ -e "$dir/$executable" ] || continue
      if ! file "$dir/$executable" | grep -qE "$file_re"; then
        echo "test-e2e: file of $target/$executable did not match $file_re"
        failures=$((failures + 1))
      fi
    done
    [ -n "$runner" ] || continue
    for executable in $executables; do
      if [ "$runner" = host ]; then
        timeout 10 "$dir/$executable" >"$dir/$executable.stdout"; got=$?
      elif [ "$runner" = wine ]; then
        timeout 20 wine "$dir/$executable" >"$dir/$executable.stdout" 2>/dev/null; got=$?
      else
        timeout 10 "$runner" "$dir/$executable" >"$dir/$executable.stdout"; got=$?
      fi
      if [ "$got" != "$(cat "$expect")" ]; then
        echo "test-e2e: $target/$executable exited with $got, expected $(cat "$expect")"
        failures=$((failures + 1))
      fi
      if ! cmp -s "$dir/$executable.stdout" "$dir/$name.out"; then
        echo "test-e2e: the output of $target/$executable differs from $name.out"
        failures=$((failures + 1))
      fi
    done
  done
  if [ -e "$dir/multi.0.o" ] && [ -e "$dir/multi.1.o" ] && [ -e "$dir/multi.2.o" ]; then
    if "$linker" -o "$dir/multi.bad" "$dir/multi.1.o" "$dir/multi.0.o" "$dir/multi.2.o" 2>/dev/null; then
      echo "test-e2e: millipede-link accepted $target/multi objects out of order"
      failures=$((failures + 1))
    fi
  fi
}

check_target x86_64-linux 'ELF 64-bit.*x86-64' '^entry code: X64\.reactorInstrs, run by ' host
if [ -x "$qemu_a64" ]; then
  check_target aarch64-linux 'ELF 64-bit.*ARM aarch64' '^entry code: A64\.reactorInstrs, run by ' "$qemu_a64"
else
  echo "test-e2e: $qemu_a64 is missing"
  failures=$((failures + 1))
fi
if [ -x "$qemu_rv64" ]; then
  check_target riscv64-linux 'ELF 64-bit.*RISC-V' '^entry code: RV64\.reactorInstrs, run by ' "$qemu_rv64"
else
  echo "test-e2e: $qemu_rv64 is missing"
  failures=$((failures + 1))
fi
check_target arm64-macos 'Mach-O.*arm64' '^entry code: .+' ""
[ -n "$wine_probe_pid" ] && wait "$wine_probe_pid" || true
if [ "$(cat "$work/wine_ok")" = yes ]; then
  check_target x86_64-windows 'PE32\+.*x86-64' '^entry code: .+' wine
else
  echo "test-e2e: wine does not run 64-bit PE here; checking files only" >&2
  check_target x86_64-windows 'PE32\+.*x86-64' '^entry code: .+' ""
fi

if [ "$failures" = 0 ]; then echo "test-e2e: green"; else echo "test-e2e: red"; exit 1; fi
