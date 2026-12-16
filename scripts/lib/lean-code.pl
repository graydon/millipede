#!/usr/bin/env perl
# lean-code.pl FILE...
#
# Check Lean files, named relative to the current directory, for the code that modularity forbids,
# and print each finding as `FILE:LINE: TEXT`. Each file is read with its comments blanked (`--` to
# the end of the line, `/-` to the first `-/`); strings are not read, because only code built to
# slip past the scan hides behind a comment marker inside a string, and the Lean-level code audit
# and `mp`'s refusal of foreign syntax, which read Lean's own parser, meet that.
# - Every file: an import of private bodies (`import all`), and the option `debug.skipKernelTC`,
#   which lets a declaration skip the kernel's check.
# - A file of the library, `Millipede.lean` or under `Millipede/`: its first line of code must be
#   `module`, so that it is a module of the module system, which sees no other module's private part.
# - A file outside `Millipede/Meta/`, the elaborator: meta code, macros, syntax and syntax
#   quotations, which can write the elaborator's registries or rewrite what `mp` generates, and
#   loading modules at run time, which `scripts/lib/Statements.lean`, the audit's reader, may do.
# - A file that declares an `mp def`: a `public section`, which would make the module's declarations
#   public wholesale, where a module exports only what it marks `public` one by one. `mp def`
#   itself refuses a function written without `public` or `private` inside such a section.
# scripts/test-modularity.sh and scripts/precommit-modularity.sh run it, so both scans apply the
# same patterns. The exit code is 1 when anything was printed.
use strict;
use warnings;

my $meta = qr{
    (?<![\w'!?.])(?:syntax|macro|macro_rules|notation\d*|infixl|infixr|infix|prefix|postfix
      |declare_syntax_cat|syntax_abbrev|elab|elab_rules|term_elab|command_elab|simproc|dsimproc
      |initialize|builtin_initialize|run_cmd|run_elab|run_meta|run_tac|by_elab|implemented_by
      |setEnv|addDecl|modifyEnv|CommandElabM|TermElabM|TacticM|MetaM|CoreM|unsafeIO|unsafeBaseIO
      |unitExt|contractExt|declExt|localExt|addLocalFn|recordContract|evalExpr)(?![\w'!?])
  | \#eval | `\( | \bLean\.Elab\b
  | \bmeta\s+(?:def|partial|unsafe|instance|abbrev|structure|section|opaque)\b
  | @\[[^\]]*\b(?:extern|export|init|tactic)\b
}x;
my $load = qr/\b(?:importModules|readModuleData)\b/;

my $found = 0;
sub report { my ($file, $n, $text) = @_; $text =~ s/\s+$//; print "$file:$n: $text\n"; $found = 1; }

for my $file (@ARGV) {
  open my $fh, '<', $file or do { report($file, 0, 'cannot be read'); next; };
  my $text = do { local $/; <$fh> } // '';
  close $fh;
  (my $code = $text) =~ s{--[^\n]*|/-.*?-/}{ (my $c = $&) =~ s/[^\n]/ /g; $c }gse;
  report($file, 0, 'an import of private bodies (import all)') if $code =~ /\bimport\s+all\b/;
  my @raw = split /\n/, $text, -1;
  my @lines = split /\n/, $code, -1;
  if ($file =~ m{^Millipede(?:/.*)?\.lean$}) {
    my ($first) = grep { /\S/ } @lines;
    report($file, 0, 'the first line of code is not `module`')
      unless defined $first && $first =~ /^\s*module\s*$/;
  }
  my $meta_exempt = $file =~ m{^Millipede/Meta/};
  my $declares_fns = !$meta_exempt && $code =~ /(?:^|\bin)\s*(?:(?:public|private)\s+)?mp\s+def\b/m;
  for my $n (1 .. @lines) {
    my $line = $lines[$n - 1];
    report($file, $n, "the option debug.skipKernelTC: $raw[$n - 1]") if $raw[$n - 1] =~ /skipKernel/;
    report($file, $n, "a public section in a module of Millipede functions: $line")
      if $declares_fns && $line =~ /^\s*(?:@\[[^\]]*\]\s*)?public\s+(?:\w+\s+)*section\b/;
    next if $meta_exempt;
    report($file, $n, "meta code, a macro or syntax outside Millipede/Meta/: $line") if $line =~ $meta;
    # erasing an instance, by which a module would change a type another module defines
    report($file, $n, "the erasure of an instance outside Millipede/Meta/: $line")
      if $line =~ /\[[^\]]*-\s*instance\b/;
    report($file, $n, "modules loaded at run time: $line")
      if $line =~ $load && $file ne 'scripts/lib/Statements.lean';
  }
}
exit $found;
