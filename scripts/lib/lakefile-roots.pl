#!/usr/bin/env perl
# Read a lakefile.toml on standard input and exit 1 when it builds a module outside Millipede/:
# a library or an executable whose root (its `roots`, `root`, or by default its `name`) is neither
# `Millipede` nor under `Millipede.`, or a table other than the package's keys, `[leanOptions]`,
# `[[lean_lib]]` and `[[lean_exe]]`, such as a dependency or an external library. Each problem is
# printed. scripts/test-modularity.sh and scripts/precommit-modularity.sh run it.
use strict;
use warnings;
local $/;
my $text = <STDIN>;
my $ok = 1;
# comments are removed before reading, so a `#` inside a string, which would cut it, is refused
if ($text =~ /"[^"\n]*#/) { print "lakefile: a string holding #\n"; $ok = 0; }
$text =~ s/#[^\n]*//g;
my @sections = split /^(?=[ \t]*\[)/m, $text;
for my $section (@sections) {
  next unless $section =~ /^[ \t]*(\[\[?)[ \t]*([^\]\s]+)[ \t]*\]/;
  my ($open, $kind) = ($1, $2);
  if ($open eq '[') {
    next if $kind eq 'leanOptions';
    print "lakefile: the table [$kind] is not allowed\n";
    $ok = 0;
    next;
  }
  if ($kind ne 'lean_lib' && $kind ne 'lean_exe') {
    print "lakefile: the table [[$kind]] is not allowed\n";
    $ok = 0;
    next;
  }
  my @roots;
  if ($section =~ /^[ \t]*roots[ \t]*=[ \t]*\[(.*?)\]/ms) {
    my $list = $1;
    @roots = ($list =~ /"([^"]*)"/g);
    if ($list =~ /'/) { print "lakefile: roots in single quotes in [[$kind]]\n"; $ok = 0; }
  } elsif ($section =~ /^[ \t]*root[ \t]*=[ \t]*"([^"]*)"/m) {
    @roots = ($1);
  } elsif ($section =~ /^[ \t]*name[ \t]*=[ \t]*"([^"]*)"/m) {
    @roots = ($1);
  } else {
    print "lakefile: a [[$kind]] with no name or root that this check can read\n";
    $ok = 0;
  }
  for my $root (@roots) {
    next if $root =~ /^Millipede(\.[A-Za-z0-9_]+)*$/;
    print "lakefile: the root $root of a [[$kind]] is outside Millipede/\n";
    $ok = 0;
  }
}
exit($ok ? 0 : 1);
