#!/usr/bin/env perl
# lean-code.pl [--header] PATTERN... < FILE
# lean-code.pl --header-only < FILE
#
# Read a Lean file on standard input, remove its comments, and print each line of the code left that
# matches one of the perl PATTERNs, as `LINE: TEXT`. scripts/test-modularity.sh and
# scripts/precommit-modularity.sh run it with the patterns of `syntax_pcre`
# (scripts/lib/modularity-patterns.sh) on every Lean file outside Millipede/Meta/, so that a macro,
# a syntax declaration or a syntax quotation is found wherever it stands on its line: after
# `open X in`, after a doc comment, in any later alternative of a `macro_rules`.
#
# The comments are removed twice, and a line is printed when it matches in either text:
# - by a lexer that reads Lean's comments, nested block comments, string literals and character
#   literals as Lean does, so that `--` or `/-` inside a string does not start a comment;
# - by the plain removal of `--` to the end of the line and of `/-` to the first `-/`, which reads
#   no strings, so that a string the lexer misreads cannot hide code either.
# Code hides from both only behind a comment marker that Lean reads inside a string and that the
# lexer reads outside one. The lexer refuses the strings it could misread, each printed as
# `LINE: a string the scanners cannot read …`, whether or not patterns are given: a raw string
# (`r"…"`, in which a backslash escapes nothing), a string that is not closed, and, in any string, a
# part `{…}` that holds a quote, a brace, a prime, a comment marker, a backslash or a line break,
# which Lean may read as an interpolated term holding a string or a character of its own. A part
# without them ends at the same `}` and the string at the same quote whether Lean reads the string
# as text or as an interpolated string.
# A prime starts a character literal wherever a token starts, that is anywhere but right after an
# identifier, as Lean's `tokenFn` reads it; the lexer reads identifiers and numbers with Lean's own
# classes of characters, so that `!'"'` is `!` and the literal `'"'`, and `℘'"…"` is the identifier
# `℘'` and a string. It also refuses, as a character literal the scanners cannot read, a literal of a
# quote, a prime, a brace, `-` or a line break, which a misread start would turn into the start or
# end of a string, of an interpolated part or of a comment. (`'/'`, which the examples use, is
# read; a `/` makes a comment marker only beside a `-`, and the literal's primes stand on both
# sides of it.)
#
# With `--header` it also refuses a file whose first line of code is not `module`, read in both
# texts. `--header-only` checks only that, in the text of the plain removal, without the lexer: the
# scanners use it for Millipede/Meta/, whose files the patterns do not apply to.
# The exit code is 1 when anything was printed, and 0 otherwise.
use strict;
use warnings;
use utf8;
binmode STDIN, ':encoding(UTF-8)';
binmode STDOUT, ':encoding(UTF-8)';

my $header = 0;
my $header_only = 0;
if (@ARGV && $ARGV[0] eq '--header') { $header = 1; shift @ARGV; }
elsif (@ARGV == 1 && $ARGV[0] eq '--header-only') { $header_only = 1; shift @ARGV; }
my @patterns = map { qr/$_/ } @ARGV;
my $text = do { local $/; <STDIN> } // '';

my @found;
sub line_of { my ($s, $pos) = @_; return 1 + (substr($s, 0, $pos) =~ tr/\n//); }
sub blank { my $t = shift; $t =~ s/[^\n]/ /g; return $t; }
sub first_line { my ($first) = grep { /\S/ } split /\n/, shift; return $first; }
sub is_module { my $line = shift; return defined $line && $line =~ /^\s*module\s*$/; }

(my $plain = $text) =~ s{(--[^\n]*)|(/-.*?-/)}{blank($&)}gse;
if ($header_only) {
  unless (is_module(first_line($plain))) {
    print "the first line of code is not `module`\n";
    exit 1;
  }
  exit 0;
}

# Lean's identifiers, character for character (`isIdFirst` and `isIdRest` of Init/Meta/Defs.lean):
# ASCII letters, `_`, and the letter-like characters (Greek but λ, Π and Σ, Coptic, polytonic Greek,
# the letter-like block, mathematical Latin letters, Latin-1 letters but × and ÷, Latin
# Extended-A); then also ASCII digits, `'`, `!`, `?` and subscripts. A character Lean reads as part of
# an identifier must be read so here, or a prime after it would be taken for a character literal.
my $letter_like = '\x{3b1}-\x{3ba}\x{3bc}-\x{3c9}\x{391}-\x{39f}\x{3a1}\x{3a2}\x{3a4}-\x{3a9}'
  . '\x{3ca}-\x{3fb}\x{1f00}-\x{1ffe}\x{2100}-\x{214f}\x{1d49c}-\x{1d59f}\x{c0}-\x{d6}\x{d8}-\x{f6}'
  . '\x{f8}-\x{ff}\x{100}-\x{17f}';
my $subscript = '\x{2080}-\x{2089}\x{2090}-\x{209c}\x{1d62}-\x{1d6a}\x{2c7c}';
my $id_first = qr/[A-Za-z_$letter_like]/;
my $id_rest = qr/[A-Za-z0-9_'!?$letter_like$subscript]/;
# a character literal that holds a quote, a prime, a brace or `-`, which the scanners refuse: read
# as anything but a character literal, it could open a string or an interpolated part, or end one
my $odd_char = qr/^'(?:"|\\"|\\'|\{|\}|-)'$/;

# the lexer: the text with every comment replaced by spaces, line breaks kept
sub lex {
  my $s = shift;
  my $out = '';
  # whether the last token read was an identifier: a prime starts a character literal at the start
  # of any other token, as Lean's `tokenFn` reads it, whatever character stands before it
  my $after_ident = 0;
  pos($s) = 0;
  while (pos($s) < length $s) {
    my $start = pos($s);
    my $was_ident = $after_ident;
    $after_ident = 0;
    if ($s =~ /\G--[^\n]*/gc) {
      $out .= blank(substr($s, $start, pos($s) - $start));
    } elsif ($s =~ /\G\/-/gc) {
      # a block comment, nested as Lean nests them; strings mean nothing inside it
      my $depth = 1;
      while ($depth > 0 && pos($s) < length $s) {
        if ($s =~ /\G\/-/gc) { $depth++; }
        elsif ($s =~ /\G-\//gc) { $depth--; }
        else { $s =~ /\G(?:[^\/\-]+|.)/gcs; }
      }
      $out .= blank(substr($s, $start, pos($s) - $start));
    } elsif ($s =~ /\G"/gc) {
      my $closed = 0;
      while (pos($s) < length $s) {
        if ($s =~ /\G\\./gcs) { next; }
        if ($s =~ /\G"/gc) { $closed = 1; last; }
        # a part that holds no quote, brace, prime, comment marker, backslash or line break, which
        # Lean reads alike as an interpolated term or as text
        if ($s =~ /\G\{(?:[^{}"'\\\n\/\-]|\/(?!-)|-(?![\-\/]))*\}/gc) { next; }
        if ($s =~ /\G\{/gc) {
          push @found, line_of($s, pos($s)) . ": a string the scanners cannot read (a brace that "
            . "starts a part holding a quote, a brace, a prime, a comment marker, a backslash or a "
            . "line break)";
          next;
        }
        $s =~ /\G[^"\\{]+/gc or $s =~ /\G./gcs;
      }
      push @found, line_of($s, $start) . ": a string the scanners cannot read (it is not closed)"
        unless $closed;
      $out .= substr($s, $start, pos($s) - $start);
    } elsif ($s =~ /\G$id_first$id_rest*/gc) {
      my $word = substr($s, $start, pos($s) - $start);
      if ($word eq 'r' && $s =~ /\G[#"]/) {
        push @found, line_of($s, $start) . ": a string the scanners cannot read (a raw string)";
      }
      $after_ident = 1;
      $out .= $word;
    } elsif ($s =~ /\G(?:0[xX][0-9a-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|[0-9][0-9_]*)/gc) {
      # a number as Lean reads it, which ends before a letter that is not a digit of its base
      $out .= substr($s, $start, pos($s) - $start);
    } elsif (!$was_ident && $s =~ /\G'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'])'/gcs) {
      my $literal = substr($s, $start, pos($s) - $start);
      if ($literal =~ $odd_char || $literal =~ /\n/) {
        push @found, line_of($s, $start) . ": a character literal the scanners cannot read (a "
          . "quote, a prime, a brace, a `-` or a line break)";
      }
      $out .= $literal;
    } else {
      $s =~ /\G./gcs;
      $out .= substr($s, $start, 1);
    }
  }
  return $out;
}

my $lexed = lex($text);

my %printed;
for my $code ($lexed, $plain) {
  my $n = 0;
  for my $line (split /\n/, $code, -1) {
    $n++;
    next if $printed{$n};
    for my $pattern (@patterns) {
      if ($line =~ $pattern) {
        (my $shown = $line) =~ s/\s+$//;
        push @found, "$n: $shown";
        $printed{$n} = 1;
        last;
      }
    }
  }
}

if ($header && !(is_module(first_line($lexed)) && is_module(first_line($plain)))) {
  push @found, "the first line of code is not `module`";
}

print "$_\n" for @found;
exit(@found ? 1 : 0);
