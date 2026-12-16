#!/usr/bin/env bash
# Move the modules of Millipede/Examples into a directory per project, as the table below and the
# last section of Millipede/Examples/README.md give them. Each file keeps its name, so the module
# Millipede.Examples.M of a group D becomes Millipede.Examples.D.M, and every namespace, and so
# every declaration and every symbol of a compiled program, stays as it was.
#
# The script moves each file with `git mv` and then rewrites, in every tracked text file but the
# top-level README.md and NEWS.md, Millipede/Examples/README.md and scripts/meta/generated.txt, the
# references to a module by its name or its path. A name is rewritten only where it names a module:
# after `import`, after `mp emit`, before `.interface`, quoted in the lakefile, between backticks,
# in a `lake build` command, in the units of an `mp program`, in a comment of a script, in the
# alternatives of a regular expression of Lake's `Built` lines, and in the loops of
# scripts/test-multimodule.sh that build `Millipede.Examples.$module`. A name
# followed by a dot and a word is a declaration, such as the program `Millipede.Examples.Lz4.lz4c`,
# and an `open` names a namespace, so neither is touched. A path is rewritten wherever it starts
# with `Examples/` and names a module, and the shell glob of the example sources gains a level.
#
# The files that scripts/lib/commit-guard.sh guards, such as scripts/test-multimodule.sh, are
# changed only with the Edit or Write tool, so the script rewrites copies of them and prints a patch
# of the changes they need instead.
#
# The script builds nothing. After it, `lake build` of the six targets checks the imports, and
# `scripts/test-generated.sh --update` stores the generated statements again, because the private
# names in them hold the module's name. The README's tables need their paths brought up to date by
# hand. A word of the table that ends in `*` stands for every module whose name starts with the
# rest, so modules added to a project later move with it, and a module of the table that the tree
# no longer holds is skipped. Run it on a clean tree.
set -euo pipefail
cd "$(dirname "$0")/../.."

table='
Wg: Wg*
Crypto: Rfc8439 CtA CtB AeadFacts Poly1305 Aead AeadProof Record Rfc7693 Blake2s Hkdf Rfc7748 Field25519 X25519
Lz4: Lz4*
Gzip: Huffman Inflate* Deflate* Gzip*
Kv: Kv*
Lru: Lru*
Net: Ipv4 Udp UdpEcho CrcRecords
Sums: Sums SumAdler SumFnv SumHex
Servers: LineProto LineServer Sessions SessionServer ConnA ConnB TimerA TimerB Meter MeterLog
Small: Basic Bounds Tokens Seeded Cat Upper CapUpper Http
Features: MultiA MultiB MultiMain MultiImporter MultiSame MultiCiteA MultiCiteB MultiCiteH MultiIdxA MultiIdxB MultiIdxC MultiPrivA MultiPrivB GenericA GenericB GenericC StackA StackB StackC CodecA CodecB CursorA CursorB WireA WireB
'

# one line "Dir Module" for each module of the table that the tree holds
pairs=$(printf '%s\n' "$table" | while read -r dir words; do
  [ -n "$dir" ] || continue
  read -r -a list <<<"$words"
  for word in "${list[@]}"; do
    if [ "${word%\*}" != "$word" ]; then
      for src in Millipede/Examples/$word.lean; do [ -f "$src" ] && echo "${dir%:} $(basename "$src" .lean)"; done
    elif [ -f "Millipede/Examples/$word.lean" ]; then
      echo "${dir%:} $word"
    else
      echo "move-by-project: Millipede/Examples/$word.lean is not in the tree and is skipped" >&2
    fi
  done
done)
[ -n "$pairs" ] || { echo "move-by-project: no module of the table is in Millipede/Examples"; exit 1; }
while read -r dir module; do
  [ ! -e "Millipede/Examples/$dir/$module.lean" ] || { echo "move-by-project: Millipede/Examples/$dir/$module.lean exists"; exit 1; }
done <<<"$pairs"
for src in Millipede/Examples/*.lean; do
  module=$(basename "$src" .lean)
  grep -qx "[A-Za-z0-9]* $module" <<<"$pairs" \
    || echo "move-by-project: $src is in no group of the table and stays where it is"
done

while read -r dir module; do
  mkdir -p "Millipede/Examples/$dir"
  git mv "Millipede/Examples/$module.lean" "Millipede/Examples/$dir/$module.lean"
done <<<"$pairs"

files=$(git ls-files -z | xargs -0 grep -lI 'Examples' -- 2>/dev/null \
  | grep -vxE 'README\.md|NEWS\.md|NEWS|Millipede/Examples/README\.md|scripts/meta/generated\.txt|scripts/examples/move-by-project\.sh' || true)
# the files that scripts/lib/commit-guard.sh lets only the Edit and Write tools change
guarded='scripts/githooks|scripts/lib/|precommit-modularity|test-modularity|test-ref-guard|test-commit-guard|test-multimodule|test-meta-audit|test-scan-seeds|\.claude/settings'
plain=$(grep -vE "$guarded" <<<"$files" || true)
held=$(grep -E "$guarded" <<<"$files" || true)

rewrite='
  BEGIN {
    for (split /\n/, $ENV{PAIRS}) { my ($d, $m) = split / /; $dir{$m} = $d; }
    $M = join "|", sort { length($b) <=> length($a) } keys %dir;
    ($loop, $build, $units) = ("", 0, 0);
    die "move-by-project: MultiA and GenericA are in different groups\n"
      unless $dir{MultiA} eq $dir{GenericA};
  }
  # a module name: not followed by a word character, nor by a dot and a word character
  my $end = qr/(?!\w|\.\w)/;
  my $name = sub { s/(?<![\w.])(Millipede\.Examples\.)($M)$end/$1$dir{$2}.$2/g };
  s/((?:(?<=\\n)|\b)import\s+(?:all\s+)?Millipede\.Examples\.)($M)$end/$1$dir{$2}.$2/g;
  s/((?:(?<=\\n)|\b)mp emit\s+Millipede\.Examples\.)($M)$end/$1$dir{$2}.$2/g;
  s/(\bExamples\.)($M)(\.interface\b)/$1$dir{$2}.$2$3/g;
  s/(?<![\w.])($M)(\.interface\b)/$dir{$1}.$1$2/g;
  s/(`Millipede\.Examples\.)($M)$end/$1$dir{$2}.$2/g;
  s/("Millipede\.Examples\.)($M)(\\?")/$1$dir{$2}.$2$3/g;
  # the lines of a `lake build` command, and the units a program links
  $build = 1 if /\blake build\b/;
  $name->() if $build;
  $build = 0 unless /\\$/;
  $units = 1 if /\bunits\s*\[/;
  if ($units) { $name->(); $units = 0 if /\]/; }
  # the comments of the scripts
  $name->() if $ARGV =~ /\.(sh|py)$/ && /^\s*#/;
  s{(Millipede\\\.Examples\\\.)\(((?:$M)(?:\|(?:$M))*)\)}{
    my ($p, $alts) = ($1, $2); my %ds = map { $dir{$_} => 1 } split /\|/, $alts;
    die "move-by-project: the alternatives $alts span groups\n" if keys %ds != 1;
    $p . (keys %ds)[0] . "\\.($alts)" }ge;
  if (/^\s*for module in ((?:$M)(?:\s+(?:$M))*); do/) {
    my %ds = map { $dir{$_} => 1 } split /\s+/, $1;
    die "move-by-project: the loop over $1 spans groups\n" if keys %ds != 1;
    $loop = (keys %ds)[0];
  }
  if ($loop ne "" && s/(Millipede\.Examples\.)(\$module\b)/$1$loop.$2/g) { $loop = ""; }
  $loop = "" if /^\s*done\b/;
  s{^olean=\.lake/build/lib/lean/Millipede/Examples$}{olean=.lake/build/lib/lean/Millipede/Examples/$dir{MultiA}};
  s{(?<!\w)((?:Millipede/)?Examples/)($M)(?![\w/])}{$1$dir{$2}/$2}g;
  s{Millipede/Examples/\*\.lean}{Millipede/Examples/*/*.lean}g;
'
PAIRS="$pairs" perl -i -pe "$rewrite" $plain
echo "move-by-project: moved $(wc -l <<<"$pairs") modules and rewrote the references in $(wc -w <<<"$plain") files"

# The guarded files are rewritten in copies, and their changes written as a patch to apply by hand.
if [ -n "$held" ]; then
  copies=$(mktemp -d)
  for f in $held; do mkdir -p "$copies/$(dirname "$f")"; cp "$f" "$copies/$f"; done
  (cd "$copies" && PAIRS="$pairs" perl -i -pe "$rewrite" $held)
  patch=$copies/guarded.patch
  for f in $held; do diff -u --label "a/$f" --label "b/$f" "$f" "$copies/$f" >>"$patch" || true; done
  if [ -s "$patch" ]; then
    echo "move-by-project: the guarded files $(grep '^+++ ' "$patch" | sed 's#^+++ b/##' | tr '\n' ' ')need the changes of $patch, made with the Edit tool"
  fi
fi
for top in README.md NEWS.md NEWS; do
  if [ -f "$top" ] && grep -qE 'Examples[./]' "$top"; then
    echo "move-by-project: $top names example modules, and is left for its author to update"
  fi
done
echo "move-by-project: now build, and store the generated statements with scripts/test-generated.sh --update"
