#!/usr/bin/env bash
# The compiler works one module at a time. This test fails when a whole-program operation appears
# in the library, the arena library, the examples or the scripts: a list of Core modules, a
# concatenation of the functions or bodies of several modules, the removed whole-program driver
# entry points, or a registry that carries Core bodies into importing modules.
#
# Seeded check: `--seed` plants a temporary file that joins several modules' functions, and the
# test must then fail.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

. "$root/scripts/lib/modularity-patterns.sh"

# Only the documents of doc/agents/ are left out, which describe the patterns in prose; a Lean file,
# a script or a lakefile there is read like any other (`:!doc/agents/*` once left out every file
# there, Lean files included).
files=$(git ls-files '*.lean' 'Millipede/*.lean' 'scripts/*.lean' 'scripts/*.sh' 'scripts/*.py' 'doc/*.md' \
  'lakefile.toml' ':!doc/agents/*.md' \
  | grep -v -e '^scripts/test-modularity\.sh$' -e '^scripts/lib/modularity-patterns\.sh$' -e '^scripts/precommit-modularity\.sh$')

seed=${1:-}
if [ "$seed" = "--seed" ]; then
  # Plant a file that joins several modules' functions and expect the scan to find it.
  planted=$(mktemp --suffix=.lean)
  printf 'def everything (ms : List Core.Module) := ms.flatMap Core.Module.fns\n' > "$planted"
  files="$files $planted"
  trap 'rm -f "$planted"' EXIT
fi
status=0
for pattern in "${patterns[@]}"; do
  hits=$(grep -nE "$pattern" $files 2>/dev/null || true)
  if [ -n "$hits" ]; then
    echo "modularity: whole-program pattern '$pattern':"
    echo "$hits"
    status=1
  fi
done

# an `import all` split across lines or by a comment, which a scan line by line misses
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  if perl -0777 -ne 'exit 1 if /(^|\n)[ \t]*(public[ \t\n]+)?(meta[ \t\n]+)?import(\s|\/-.*?-\/|--[^\n]*\n)+all\b/s' "$file"; then :; else
    echo "modularity: an import of private bodies (import all) in $file"
    status=1
  fi
done

# a second, independent search for the same: comments removed in one left-to-right pass, then
# `import` followed by `all` anywhere, which also finds an `import all` behind a comment on its line
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  if perl -0777 -ne 's{(--[^\n]*)|(/-.*?-/)}{ }gs; exit 1 if /\bimport\s+all\b/s' "$file"; then :; else
    echo "modularity: an import of private bodies (import all, behind a comment) in $file"
    status=1
  fi
done

# meta code outside the elaborator, which could write its registries or build terms the proof
# checks do not see
meta_any=()
for pattern in "${meta_patterns[@]}"; do meta_any+=(-e "$pattern"); done
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  # one grep for all the patterns first, which matches exactly when one of them does; each pattern
  # is then searched alone only in a file that matched, to name it
  grep -qE "${meta_any[@]}" "$file" 2>/dev/null || continue
  for pattern in "${meta_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: meta code outside Millipede/Meta/ ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

# a tracked path that the scans above would not read: git quotes a path with other than plain
# characters, and the shell splits one with whitespace, so such a file would be skipped
odd=$(git ls-files -z | tr '\0' '\n' | grep -vE '^[A-Za-z0-9_./+-]+$' || true)
if [ -n "$odd" ]; then
  echo "modularity: tracked paths with characters the scans cannot read (use plain names):"
  printf '%s\n' "$odd"
  status=1
fi
# a tracked symbolic link, whose target the scans would read only where it happens to exist
links=$(git ls-files -s | awk '$1 == "120000" { print $4 }')
if [ -n "$links" ]; then
  echo "modularity: tracked symbolic links (the scans cannot vouch for their targets):"
  printf '%s\n' "$links"
  status=1
fi

# the same read safely: `tr` above splits a name holding a newline into two plain-looking lines, so
# each name is read whole, separated by NUL, and refused when it holds anything but plain characters
odd_names=""
while IFS= read -r -d '' path; do
  case "$path" in
    *[!A-Za-z0-9_./+-]*|'') odd_names="$odd_names$(printf '%q' "$path")"$'\n' ;;
  esac
done < <(git ls-files -z)
if [ -n "$odd_names" ]; then
  echo "modularity: tracked paths with characters the scans cannot read, newlines included (use plain names):"
  printf '%s' "$odd_names"
  status=1
fi
# and git's own quoting: a path git prints in quotes is one the scans cannot read
quoted=$(git ls-files | grep -E '^"' || true)
if [ -n "$quoted" ]; then
  echo "modularity: tracked paths git prints quoted (use plain names):"
  printf '%s\n' "$quoted"
  status=1
fi
# a submodule, whose files the scans do not read, and git attributes, which can make `git diff`
# print "Binary files differ" instead of the lines a change adds, or run filters on checkout
gitlinks=$(git ls-files -s | awk '$1 == "160000" { print $4 }')
if [ -n "$gitlinks" ]; then
  echo "modularity: tracked submodules (the scans do not read their files):"
  printf '%s\n' "$gitlinks"
  status=1
fi
attributes=$(git ls-files -z | tr '\0' '\n' | grep -E '(^|/)\.git(attributes|modules)$' || true)
if [ -n "$attributes" ]; then
  echo "modularity: tracked .gitattributes or .gitmodules (they can hide a change from the scans):"
  printf '%s\n' "$attributes"
  status=1
fi
# a Lean file outside the library and the scripts, which the build or a lakefile could still reach
# while the scans of the library would not expect it there
stray=$(git ls-files -z '*.lean' | tr '\0' '\n' | grep -vE '^(Millipede\.lean|Millipede/.+|scripts/.+)$' || true)
if [ -n "$stray" ]; then
  echo "modularity: tracked Lean files outside Millipede/ and scripts/:"
  printf '%s\n' "$stray"
  status=1
fi

# meta code split across lines, such as an attribute `@[` with `init f]` on the next line, or
# `meta` with `def` on the next line, read in the whole file (`meta import` is allowed)
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  if ! perl -0777 -ne "exit 1 if /${meta_multiline[0]}/s" "$file"; then
    echo "modularity: meta code outside Millipede/Meta/ ('${meta_multiline[0]}', across lines) in $file"
    status=1
  fi
  if ! perl -0777 -ne "s{(--[^\n]*)|(/-.*?-/)}{ }gs; exit 1 if /${meta_multiline[1]}/s" "$file"; then
    echo "modularity: meta code outside Millipede/Meta/ ('${meta_multiline[1]}', across lines) in $file"
    status=1
  fi
done

# the elaborator's state by its short name, in a file that opens, enters or imports Lean
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  grep -qE "$lean_open_marker" "$file" || continue
  for pattern in "${lean_open_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: the elaborator's state outside Millipede/Meta/ ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

# `Core.State` outside the files of `core_state_exempt`
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  printf '%s\n' "$file" | grep -qE "$core_state_exempt" && continue
  hits=$(perl -ne "print \"\$.:\$_\" if /$core_state_pcre/" "$file")
  if [ -n "$hits" ]; then
    echo "modularity: Core.State, which may be the elaborator's, outside Millipede/Meta/ in $file:"
    echo "$hits"
    status=1
  fi
done

# `getThe` outside Millipede/Meta/, except in a list of simp lemmas of the file of `getthe_exempt`
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  hits=$(grep -nE "$getthe_pattern" "$file" 2>/dev/null || true)
  if printf '%s\n' "$file" | grep -qE "$getthe_exempt"; then
    hits=$(grep -nE "$getthe_pattern" "$file" | grep -vE "^[0-9]+:${getthe_simp_line#^}" || true)
  fi
  if [ -n "$hits" ]; then
    echo "modularity: meta code outside Millipede/Meta/ ('$getthe_pattern') in $file:"
    echo "$hits"
    status=1
  fi
done

# input and output on files and processes outside the files listed in `io_exempt`
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$io_exempt" && continue
  for pattern in "${io_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: input and output on files or processes ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
  printf '%s\n' "$file" | grep -qE "$io_library" || continue
  printf '%s\n' "$file" | grep -qE "$io_library_exempt" && continue
  for pattern in "${io_library_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: input and output in the library ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

# syntax, macros, notation and syntax quotations outside Millipede/Meta/, read in the code with its
# comments removed, strings the scanners cannot read, and the `module` header of the library's files
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  if printf '%s\n' "$file" | grep -qE "$meta_exempt"; then
    hits=$(perl "$root/scripts/lib/lean-code.pl" --header-only <"$file" 2>&1)
    code=$?
  else
    header=()
    printf '%s\n' "$file" | grep -qE "$module_header" && header=(--header)
    hits=$(perl "$root/scripts/lib/lean-code.pl" "${header[@]}" "${syntax_pcre[@]}" <"$file" 2>&1)
    code=$?
  fi
  if [ "$code" -ne 0 ] || [ -n "$hits" ]; then
    echo "modularity: syntax, a macro or a syntax quotation outside Millipede/Meta/, a string the scans cannot read, or no module header, in $file:"
    echo "$hits"
    status=1
  fi
done

# a tracked file under Millipede/Meta/ that the list of the elaborator's files does not hold: a new or
# renamed file there would be exempt from the refusals of meta code and syntax
listed=$(grep -vE '^[[:space:]]*(#|$)' "$meta_files_list" 2>/dev/null || true)
unlisted=$(git ls-files -z | tr '\0' '\n' | grep -E "$meta_files_dir" | grep -vxF -f <(printf '%s\n' "$listed") || true)
if [ -n "$unlisted" ]; then
  echo "modularity: files under Millipede/Meta/ not listed in $meta_files_list (a new or renamed file of the elaborator is added to the list by the lead, in an audited edit):"
  printf '%s\n' "$unlisted"
  status=1
fi

# the file of the proofs' tactic macros, held to tactic macros that only rewrite tactics, and options
# under `debug` in every Lean file, Millipede/Meta/ included
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  if printf '%s\n' "$file" | grep -qE "$proof_tactics_file"; then
    hits=$(perl "$root/scripts/lib/lean-code.pl" "${proof_tactics_pcre[@]}" <"$file" 2>&1)
    if [ $? -ne 0 ] || [ -n "$hits" ]; then
      echo "modularity: more than tactic macros that only rewrite tactics, in $file:"
      echo "$hits"
      status=1
    fi
  fi
  for pattern in "${debug_patterns[@]}"; do
    hits=$(grep -nE -- "$pattern" "$file" 2>/dev/null || true)
    if printf '%s\n' "$file" | grep -qE "$debug_exempt"; then
      hits=$(printf '%s\n' "$hits" | grep -vE "^[0-9]+:${debug_exempt_line#^}" || true)
    fi
    if [ -n "$hits" ]; then
      echo "modularity: an option under debug ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

# a lakefile that builds or loads code from outside Millipede/; Lake reads lakefile.lean before
# lakefile.toml, and a tracked lakefile.lean is refused above as a Lean file outside Millipede/
if git ls-files --error-unmatch lakefile.toml >/dev/null 2>&1; then
  for pattern in "${lakefile_patterns[@]}"; do
    hits=$(grep -nE "$pattern" lakefile.toml || true)
    if [ -n "$hits" ]; then
      echo "modularity: the lakefile builds or loads code from outside Millipede/ ('$pattern'):"
      echo "$hits"
      status=1
    fi
  done
  if ! perl "$root/scripts/lib/lakefile-roots.pl" <lakefile.toml; then
    echo "modularity: the lakefile has a library or executable whose root is outside Millipede/"
    status=1
  fi
else
  echo "modularity: lakefile.toml is not tracked"
  status=1
fi

# loading modules at run time outside the elaborator and the audit's reader of claims
for file in $files; do
  case "$file" in *.lean) ;; *) continue ;; esac
  printf '%s\n' "$file" | grep -qE "$import_exempt" && continue
  for pattern in "${import_patterns[@]}"; do
    hits=$(grep -nE "$pattern" "$file" 2>/dev/null || true)
    if [ -n "$hits" ]; then
      echo "modularity: modules loaded at run time ('$pattern') in $file:"
      echo "$hits"
      status=1
    fi
  done
done

if [ "$status" = 0 ]; then
  echo "modularity: ok"
else
  echo "modularity: red"
fi
exit $status
