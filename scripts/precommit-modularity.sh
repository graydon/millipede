#!/usr/bin/env bash
# Refuse a change that adds a whole-program pattern. With no arguments it reads the lines the
# commit being made adds (the staged index, or the temporary index git uses for
# `git commit -- <paths>`); with two commits OLD NEW it reads the lines that NEW adds to OLD, so
# the reference-transaction hook can check every branch update, however it is made. Only added
# lines are read, so another agent's uncommitted work does not block an unrelated commit, and a
# change that removes a whole-program pattern always passes. Exit code 2 refuses the change.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. "$root/scripts/lib/modularity-patterns.sh"
# Only the documents of doc/agents/ are left out, which describe the patterns in prose; a Lean file,
# a script or a lakefile there is read like any other (`:!doc/agents/*` once left out every file
# there, Lean files included).
scope=(-- '*.lean' '*.sh' '*.py' '*.toml' '*.md' '*.json'
  ':!scripts/test-modularity.sh' ':!scripts/lib/modularity-patterns.sh'
  ':!scripts/precommit-modularity.sh' ':!doc/agents/*.md')
# Every diff is read as text, without the conversions or external programs that git attributes or
# configuration can attach to a path, which would print "Binary files differ" or other text in place
# of the lines a change adds.
plain=(--text --no-textconv --no-ext-diff)
if [ $# -eq 2 ]; then
  diff_output=$(git diff "${plain[@]}" --unified=0 "$1" "$2" "${scope[@]}")
else
  diff_output=$(git diff "${plain[@]}" --cached --unified=0 "${scope[@]}")
fi
added=$(printf '%s\n' "$diff_output" | grep -E '^\+[^+]' || true)
hits=""
for pattern in "${patterns[@]}"; do
  found=$(printf '%s\n' "$added" | grep -E -- "$pattern" || true)
  [ -n "$found" ] && hits="$hits\npattern '$pattern':\n$found"
done
# each Lean file the change adds or modifies, read whole at the new revision: an import of private
# bodies however it is spelled, and meta code in the lines it adds outside Millipede/Meta/
if [ $# -eq 2 ]; then
  changed=$(git diff --name-only --diff-filter=ACMRT "$1" "$2" -- '*.lean')
  every=$(git diff -z --name-only --diff-filter=ACMRT "$1" "$2" | tr '\0' '\n')
else
  changed=$(git diff --cached --name-only --diff-filter=ACMRT -- '*.lean')
  every=$(git diff --cached -z --name-only --diff-filter=ACMRT | tr '\0' '\n')
fi
# a path that the checks below would not read: git quotes a path with other than plain
# characters, and the shell splits one with whitespace, so such a file would be skipped
odd=$(printf '%s\n' "$every" | grep -vE '^([A-Za-z0-9_./+-]+)?$' || true)
[ -n "$odd" ] && hits="$hits\npaths with characters the checks cannot read (use plain names):\n$odd"
# a symbolic link the change adds, whose target the checks would not read
if [ $# -eq 2 ]; then
  links=$(git diff --raw --no-abbrev --diff-filter=ACMRT "$1" "$2" | awk '$2 == "120000" { print $NF }')
else
  links=$(git diff --cached --raw --no-abbrev --diff-filter=ACMRT | awk '$2 == "120000" { print $NF }')
fi
[ -n "$links" ] && hits="$hits\nsymbolic links (the checks cannot vouch for their targets):\n$links"
# the same read safely: `tr` above splits a name holding a newline into two plain-looking lines, so
# each name the change adds or modifies is read whole, separated by NUL, and refused when it holds
# anything but plain characters
odd_names=""
while IFS= read -r -d '' path; do
  case "$path" in
    *[!A-Za-z0-9_./+-]*|'') odd_names="$odd_names$(printf '%q' "$path")"$'\n' ;;
  esac
done < <(if [ $# -eq 2 ]; then git diff -z --name-only --diff-filter=ACMRTUXB "$1" "$2"; else git diff --cached -z --name-only --diff-filter=ACMRTUXB; fi)
[ -n "$odd_names" ] && hits="$hits\npaths with characters the checks cannot read, newlines included (use plain names):\n$odd_names"
# and git's own quoting: a path git prints in quotes is one the checks cannot read
if [ $# -eq 2 ]; then
  quoted=$(git diff --name-only "$1" "$2" | grep -E '^"' || true)
else
  quoted=$(git diff --cached --name-only | grep -E '^"' || true)
fi
[ -n "$quoted" ] && hits="$hits\npaths git prints quoted (use plain names):\n$quoted"
# a submodule the change adds, whose files the checks do not read
if [ $# -eq 2 ]; then
  gitlinks=$(git diff --raw --no-abbrev --diff-filter=ACMRT "$1" "$2" | awk '$2 == "160000" { print $NF }')
else
  gitlinks=$(git diff --cached --raw --no-abbrev --diff-filter=ACMRT | awk '$2 == "160000" { print $NF }')
fi
[ -n "$gitlinks" ] && hits="$hits\nsubmodules (the checks do not read their files):\n$gitlinks"
# git attributes and submodule lists, which can make `git diff` hide the lines a change adds, run
# filters on checkout, or bring in files the checks do not read
attributes=$(printf '%s\n' "$every" | grep -E '(^|/)\.git(attributes|modules)$' || true)
[ -n "$attributes" ] && hits="$hits\n.gitattributes or .gitmodules (they can hide a change from the checks):\n$attributes"
# a Lean file outside the library and the scripts
stray=$(printf '%s\n' "$every" | grep -E '\.lean$' | grep -vE '^(Millipede\.lean|Millipede/.+|scripts/.+)$' || true)
[ -n "$stray" ] && hits="$hits\nLean files outside Millipede/ and scripts/:\n$stray"
# a file under Millipede/Meta/ that the list of the elaborator's files, as the change records it, does
# not hold: a new or renamed file there would be exempt from the refusals of meta code and syntax
if [ $# -eq 2 ]; then
  listed=$(git show --no-textconv "$2:$meta_files_list" 2>/dev/null | grep -vE '^[[:space:]]*(#|$)' || true)
else
  listed=$(git show --no-textconv ":$meta_files_list" 2>/dev/null | grep -vE '^[[:space:]]*(#|$)' || true)
fi
unlisted=$(printf '%s\n' "$every" | grep -E "$meta_files_dir" | grep -vxF -f <(printf '%s\n' "$listed") || true)
[ -n "$unlisted" ] && hits="$hits\nfiles under Millipede/Meta/ not listed in $meta_files_list (a new or renamed file of the elaborator is added to the list by the lead, in an audited edit):\n$unlisted"
# a lakefile that builds or loads code from outside Millipede/: the lines it adds, and the roots of
# its libraries and executables as it is after the change
if printf '%s\n' "$every" | grep -qxE 'lakefile\.toml'; then
  if [ $# -eq 2 ]; then
    lake_added=$(git diff "${plain[@]}" --unified=0 "$1" "$2" -- lakefile.toml | grep -E '^\+[^+]' || true)
    lake_content=$(git show --no-textconv "$2:lakefile.toml")
  else
    lake_added=$(git diff "${plain[@]}" --cached --unified=0 -- lakefile.toml | grep -E '^\+[^+]' || true)
    lake_content=$(git show --no-textconv ":lakefile.toml")
  fi
  for pattern in "${lakefile_patterns[@]}"; do
    found=$(printf '%s\n' "$lake_added" | grep -E -- "$pattern" || true)
    [ -n "$found" ] && hits="$hits\nthe lakefile builds or loads code from outside Millipede/ ('$pattern'):\n$found"
  done
  if ! roots=$(printf '%s\n' "$lake_content" | perl "$root/scripts/lib/lakefile-roots.pl"); then
    hits="$hits\nthe lakefile has a library or executable whose root is outside Millipede/:\n$roots"
  fi
fi
if printf '%s\n' "$every" | grep -qE '(^|/)lakefile\.lean$'; then
  hits="$hits\na lakefile.lean, which Lake reads before lakefile.toml"
fi
for file in $changed; do
  if [ $# -eq 2 ]; then content=$(git show --no-textconv "$2:$file"); else content=$(git show --no-textconv ":$file"); fi
  if ! printf '%s' "$content" | perl -0777 -ne 'exit 1 if /(^|\n)[ \t]*(public[ \t\n]+)?(meta[ \t\n]+)?import(\s|\/-.*?-\/|--[^\n]*\n)+all\b/s' \
     || ! printf '%s' "$content" | perl -0777 -ne 's{(--[^\n]*)|(/-.*?-/)}{ }gs; exit 1 if /\bimport\s+all\b/s'; then
    hits="$hits\nan import of private bodies (import all) in $file"
  fi
  if [ $# -eq 2 ]; then
    file_added=$(git diff "${plain[@]}" --unified=0 "$1" "$2" -- "$file" | grep -E '^\+[^+]' | sed 's/^+//' || true)
  else
    file_added=$(git diff "${plain[@]}" --cached --unified=0 -- "$file" | grep -E '^\+[^+]' | sed 's/^+//' || true)
  fi
  # input and output on files and processes outside the files listed in `io_exempt`
  if ! printf '%s\n' "$file" | grep -qE "$io_exempt"; then
    for pattern in "${io_patterns[@]}"; do
      found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
      [ -n "$found" ] && hits="$hits\ninput and output on files or processes ('$pattern') in $file:\n$found"
    done
    if printf '%s\n' "$file" | grep -qE "$io_library" && ! printf '%s\n' "$file" | grep -qE "$io_library_exempt"; then
      for pattern in "${io_library_patterns[@]}"; do
        found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
        [ -n "$found" ] && hits="$hits\ninput and output in the library ('$pattern') in $file:\n$found"
      done
    fi
  fi
  # syntax, macros, notation and syntax quotations outside Millipede/Meta/, read in the whole file as
  # it is after the change with its comments removed, strings the scans cannot read, and the
  # `module` header of the library's files
  if printf '%s\n' "$file" | grep -qE "$meta_exempt"; then
    found=$(printf '%s' "$content" | perl "$root/scripts/lib/lean-code.pl" --header-only 2>&1)
    code=$?
  else
    header=()
    printf '%s\n' "$file" | grep -qE "$module_header" && header=(--header)
    found=$(printf '%s' "$content" | perl "$root/scripts/lib/lean-code.pl" "${header[@]}" "${syntax_pcre[@]}" 2>&1)
    code=$?
  fi
  if [ "$code" -ne 0 ] || [ -n "$found" ]; then
    hits="$hits\nsyntax, a macro or a syntax quotation outside Millipede/Meta/, a string the scans cannot read, or no module header, in $file:\n$found"
  fi
  # the file of the proofs' tactic macros, held to tactic macros that only rewrite tactics
  if printf '%s\n' "$file" | grep -qE "$proof_tactics_file"; then
    found=$(printf '%s' "$content" | perl "$root/scripts/lib/lean-code.pl" "${proof_tactics_pcre[@]}" 2>&1)
    if [ $? -ne 0 ] || [ -n "$found" ]; then
      hits="$hits\nmore than tactic macros that only rewrite tactics, in $file:\n$found"
    fi
  fi
  # options under `debug`, in every Lean file, Millipede/Meta/ included
  for pattern in "${debug_patterns[@]}"; do
    found=$(printf '%s\n' "$content" | grep -nE -- "$pattern" || true)
    if printf '%s\n' "$file" | grep -qE "$debug_exempt"; then
      found=$(printf '%s\n' "$found" | grep -vE "^[0-9]+:${debug_exempt_line#^}" || true)
    fi
    [ -n "$found" ] && hits="$hits\nan option under debug ('$pattern') in $file:\n$found"
  done
  if ! printf '%s\n' "$file" | grep -qE "$meta_exempt"; then
    # meta code split across lines, read in the whole file as it is after the change
    if ! printf '%s' "$content" | perl -0777 -ne "exit 1 if /${meta_multiline[0]}/s" \
       || ! printf '%s' "$content" | perl -0777 -ne "s{(--[^\n]*)|(/-.*?-/)}{ }gs; exit 1 if /${meta_multiline[1]}/s"; then
      hits="$hits\nmeta code outside Millipede/Meta/, across lines, in $file"
    fi
    # the elaborator's state by its short name, in a file that opens, enters or imports Lean
    if printf '%s\n' "$content" | grep -qE "$lean_open_marker"; then
      for pattern in "${lean_open_patterns[@]}"; do
        found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
        [ -n "$found" ] && hits="$hits\nthe elaborator's state outside Millipede/Meta/ ('$pattern') in $file:\n$found"
      done
    fi
    # `getThe`, except in a list of simp lemmas of the file of `getthe_exempt`
    found=$(printf '%s\n' "$file_added" | grep -E -- "$getthe_pattern" || true)
    if printf '%s\n' "$file" | grep -qE "$getthe_exempt"; then
      found=$(printf '%s\n' "$found" | grep -vE -- "$getthe_simp_line" || true)
    fi
    [ -n "$found" ] && hits="$hits\nmeta code outside Millipede/Meta/ ('$getthe_pattern') in $file:\n$found"
    # `Core.State` outside the files of `core_state_exempt`
    if ! printf '%s\n' "$file" | grep -qE "$core_state_exempt"; then
      found=$(printf '%s\n' "$file_added" | perl -ne "print if /$core_state_pcre/")
      [ -n "$found" ] && hits="$hits\nCore.State, which may be the elaborator's, outside Millipede/Meta/ in $file:\n$found"
    fi
  fi
  if ! printf '%s\n' "$file" | grep -qE "$import_exempt"; then
    for pattern in "${import_patterns[@]}"; do
      found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
      [ -n "$found" ] && hits="$hits\nmodules loaded at run time ('$pattern') in $file:\n$found"
    done
  fi
  printf '%s\n' "$file" | grep -qE "$meta_exempt" && continue
  for pattern in "${meta_patterns[@]}"; do
    found=$(printf '%s\n' "$file_added" | grep -E -- "$pattern" || true)
    [ -n "$found" ] && hits="$hits\nmeta code outside Millipede/Meta/ ('$pattern') in $file:\n$found"
  done
done
if [ -n "$hits" ]; then
  printf 'BLOCKED: this change adds a whole-program operation. Millipede compiles strictly one module at a time; a caller sees a callee only through its declaration.%b\n' "$hits" >&2
  exit 2
fi
exit 0
