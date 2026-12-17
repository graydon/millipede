#!/usr/bin/env bash
# End-to-end check for minimal DWARF v4 debuginfo emission:
# - builds Millipede.Object.Dwarf and Millipede.Tests.Dwarf
# - emits ELF64 executables (ET_EXEC, ET_DYN) and relocatable objects (x86_64, aarch64, riscv64)
# - checks section headers (all .debug_* and .rela.debug_* are non-SHF_ALLOC with addr = 0)
# - checks DWARF sections with readelf, objdump, and llvm-dwarfdump --verify
# - runs emitted executables and GNU-ld-linked DWARF objects, checking exit status 42
# - verifies seeded DWARF/flag corruptions fail detection
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/good" "$work/seed"

status=0

if ! lake build Millipede.Object Millipede.Object.Dwarf Millipede.Tests.Dwarf; then
  echo "test-dwarf: lake build failed"
  exit 1
fi

if ! lake env lean -M 4096 --run scripts/elf/WriteDwarf.lean "$work/good"; then
  echo "test-dwarf: failed to write DWARF ELF samples"
  exit 1
fi

if ! lake env lean -M 4096 --run scripts/elf/WriteDwarf.lean "$work/seed" seed; then
  echo "test-dwarf: failed to write seeded corrupted ELF samples"
  exit 1
fi

expect42() {
  chmod +x "$1"
  "$1"
  local rc=$?
  if [ "$rc" -ne 42 ]; then
    echo "test-dwarf: $1 exited with $rc (expected 42)"
    status=1
  fi
}

check_non_alloc_sections() {
  local file="$1"
  local sec_out="$work/sec.txt"
  if ! readelf -S -W "$file" >"$sec_out" 2>"$work/sec.err" || [ -s "$work/sec.err" ]; then
    echo "test-dwarf: readelf -S failed on $file"
    cat "$work/sec.err"
    status=1
    return 1
  fi
  python3 - "$sec_out" "$file" <<'PY'
import re, sys
path, label = sys.argv[1], sys.argv[2]
text = open(path).read()
seen = set()
for line in text.splitlines():
    m = re.match(
        r"^\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+([0-9a-fA-F]+)\s+(.*)$",
        line,
    )
    if not m:
        continue
    name, stype, addr, off, size, es, rest = m.groups()
    if name.startswith(".debug_") or name.startswith(".rela.debug_"):
        seen.add(name)
        parts = rest.split()
        # Columns after ES are [Flg] Lk Inf Al (3 numeric fields if Flg is empty, 4 if non-empty).
        flags = parts[0] if len(parts) >= 4 else ""
        if int(addr, 16) != 0:
            print(f"test-dwarf: {label}: {name} has nonzero sh_addr 0x{addr}", file=sys.stderr)
            sys.exit(1)
        if "A" in flags:
            print(f"test-dwarf: {label}: {name} unexpectedly has SHF_ALLOC flag ({flags})", file=sys.stderr)
            sys.exit(1)
        if name.startswith(".debug_") and flags != "":
            print(f"test-dwarf: {label}: {name} expected empty flags, got {flags}", file=sys.stderr)
            sys.exit(1)
missing = {".debug_abbrev", ".debug_info", ".debug_line"} - seen
if missing:
    print(f"test-dwarf: {label}: missing debug sections {sorted(missing)}", file=sys.stderr)
    sys.exit(1)
PY
}

check_dwarf_tools() {
  local file="$1"
  local expect_types="$2"
  local out="$work/readelf.txt"
  local err="$work/readelf.err"

  if ! readelf -a -W "$file" >"$out" 2>"$err" || [ -s "$err" ] || grep -qiE 'warning:|error:' "$out"; then
    echo "test-dwarf: readelf -a reported issues on $file"
    cat "$err"
    grep -iE 'warning:|error:' "$out" || true
    status=1
  fi

  check_non_alloc_sections "$file" || status=1

  if ! readelf --debug-dump=info,line,abbrev "$file" >"$out" 2>"$err" || [ -s "$err" ] || grep -qiE 'warning:|error:' "$out"; then
    echo "test-dwarf: readelf --debug-dump failed on $file"
    cat "$err"
    status=1
  fi

  for needle in DW_TAG_compile_unit DW_TAG_subprogram DW_AT_low_pc DW_AT_high_pc "Line Number Statements"; do
    if ! grep -q "$needle" "$out"; then
      echo "test-dwarf: readelf --debug-dump output on $file missing $needle"
      status=1
    fi
  done

  if [ "$expect_types" = "1" ]; then
    for needle in DW_TAG_base_type DW_TAG_pointer_type DW_TAG_structure_type DW_TAG_member DW_TAG_array_type; do
      if ! grep -q "$needle" "$out"; then
        echo "test-dwarf: readelf --debug-dump output on $file missing type DIE $needle"
        status=1
      fi
    done
  fi

  if command -v objdump >/dev/null 2>&1; then
    if ! objdump --dwarf=info,rawline,abbrev "$file" >"$work/objdump.txt" 2>"$work/objdump.err" || [ -s "$work/objdump.err" ]; then
      echo "test-dwarf: objdump --dwarf failed on $file"
      cat "$work/objdump.err"
      status=1
    fi
  fi

  if command -v llvm-dwarfdump >/dev/null 2>&1; then
    if ! llvm-dwarfdump --verify "$file" >"$work/verify.txt" 2>"$work/verify.err" || \
       [ -s "$work/verify.err" ] || grep -qiE 'warning:|error:' "$work/verify.txt"; then
      echo "test-dwarf: llvm-dwarfdump --verify failed or warned on $file"
      cat "$work/verify.txt" "$work/verify.err"
      status=1
    fi
  fi
}

for bin in exec-linked exec-pie exec-exit42; do
  check_dwarf_tools "$work/good/$bin" 1
  expect42 "$work/good/$bin"
done

for obj in exit42.o answer.o multi.o a64.o rv64.o; do
  check_dwarf_tools "$work/good/$obj" 1
done
check_dwarf_tools "$work/good/start-dwarf.o" 0

check_multi_fn_and_lines() {
  local file="$1"
  local info_out="$work/multi-info.txt"
  local line_out="$work/multi-line.txt"
  if ! readelf --debug-dump=decodedline "$file" >"$line_out" 2>"$work/line.err" || \
     [ -s "$work/line.err" ]; then
    echo "test-dwarf: readelf --debug-dump=decodedline failed on $file"
    cat "$work/line.err"
    status=1
  fi
  if ! readelf --debug-dump=info "$file" >"$info_out" 2>"$work/info.err" || \
     [ -s "$work/info.err" ]; then
    echo "test-dwarf: readelf --debug-dump=info failed on $file"
    cat "$work/info.err"
    status=1
  fi
  shift
  for sym in "$@"; do
    if ! grep -q "$sym" "$info_out"; then
      echo "test-dwarf: $file missing subprogram $sym in .debug_info"
      status=1
    fi
  done
}

# Verify multi-function subprograms and decoded source line mappings on executables
for bin in exec-linked exec-pie; do
  check_multi_fn_and_lines "$work/good/$bin" exit_answer _start
  for needle in "answer.mp" "start.mp"; do
    if ! grep -q "$needle" "$work/multi-line.txt"; then
      echo "test-dwarf: $bin decoded line table missing $needle"
      status=1
    fi
  done
done

# Verify exit42 decl_file has no duplicated src/src/ segment
if readelf --debug-dump=info "$work/good/exec-exit42" | grep -q "src/src/exit42.mp"; then
  echo "test-dwarf: exec-exit42 has duplicated src/src/ path"
  status=1
fi

# Verify multi.o relocations (.rela.debug_info has 3 relocs for CU + 2 subprograms)
if ! readelf -r -W "$work/good/multi.o" >"$work/multi-relocs.txt" 2>"$work/reloc.err" || \
   [ -s "$work/reloc.err" ]; then
  echo "test-dwarf: readelf -r failed on multi.o"
  cat "$work/reloc.err"
  status=1
fi
if [ "$(grep -c "R_X86_64_64" "$work/multi-relocs.txt")" -ne 4 ]; then
  echo "test-dwarf: multi.o expected 4 R_X86_64_64 relocations (3 info + 1 line)"
  cat "$work/multi-relocs.txt"
  status=1
fi
check_multi_fn_and_lines "$work/good/multi.o" helper _start

if command -v gcc >/dev/null 2>&1; then
  if gcc -nostdlib -static -o "$work/good/ld-linked" "$work/good/answer.o" "$work/good/start-plain.o" 2>"$work/ld1.err"; then
    check_dwarf_tools "$work/good/ld-linked" 1
    expect42 "$work/good/ld-linked"
  else
    echo "test-dwarf: gcc link failed on answer.o start-plain.o"
    cat "$work/ld1.err"
    status=1
  fi

  if gcc -nostdlib -static -o "$work/good/ld-exit42" "$work/good/exit42.o" 2>"$work/ld2.err"; then
    check_dwarf_tools "$work/good/ld-exit42" 1
    expect42 "$work/good/ld-exit42"
  else
    echo "test-dwarf: gcc link failed on exit42.o"
    cat "$work/ld2.err"
    status=1
  fi

  if gcc -nostdlib -static -o "$work/good/ld-multi" "$work/good/multi.o" 2>"$work/ld3.err"; then
    check_dwarf_tools "$work/good/ld-multi" 1
    check_multi_fn_and_lines "$work/good/ld-multi" helper _start
    expect42 "$work/good/ld-multi"
  else
    echo "test-dwarf: gcc link failed on multi.o"
    cat "$work/ld3.err"
    status=1
  fi
fi

# Seeded negative checks: corrupted flags and corrupted DWARF version must fail verification
if check_non_alloc_sections "$work/seed/seed-alloc" 2>/dev/null; then
  echo "test-dwarf: seeded SHF_ALLOC flag on .debug_line was not rejected"
  status=1
fi

bad_ver_caught=0
if command -v llvm-dwarfdump >/dev/null 2>&1; then
  if ! llvm-dwarfdump --verify "$work/seed/seed-bad-ver" >/dev/null 2>&1; then
    bad_ver_caught=1
  fi
fi
if readelf --debug-dump=line "$work/seed/seed-bad-ver" 2>&1 | grep -qiE 'warning:|error:|only version'; then
  bad_ver_caught=1
fi
if [ "$bad_ver_caught" = 0 ]; then
  echo "test-dwarf: seeded bad .debug_line version was not caught"
  status=1
fi

if [ "$status" = 0 ]; then echo "test-dwarf: ok"; else echo "test-dwarf: red"; fi
exit "$status"
