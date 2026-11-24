# Information flow and formats

This document describes two parts of the design. Information-flow labels, which track which
data is secret and which is untrusted, are built for Core terms. Format descriptions, which
describe binary messages as data, are built in part.

## Information flow

A label marks how secret or how untrusted a value is. The labels form a lattice that the user
chooses, and the two built are integrity, with `trusted` below `untrusted`, and confidentiality,
with `pub` below `secret`. A policy gives each extern symbol the label of its sink, which bounds
the arguments and the context of a call, and the labels of its result and of the bytes it writes,
which mark the sources of data. A function declares its labels in its
signature, where `Sec ℓ T` is a `T` labelled `ℓ` and anything unlabelled has the least label, and
a structure declares the labels of its fields in the same way. `mp policy` puts a policy in force
for a section, and each `mp def` under it is checked as it is defined. `mp flow` checks existing
unlabelled code under a policy.

The checker walks the Core term of a function and builds a derivation of the flow judgment, which
the kernel checks, so the checker is not trusted. A call of a function checked with labels cites
the callee's derivation at its declared labels, so a check costs the same at any depth of calls. The rules join the labels
of an operation's operands and raise the result of a test by the label of its condition. They
keep the components of a pair and the fields of every structure, nested ones included, apart, and
they allow an extern call only when its arguments and every test around it are at most its sink.
A generic function is checked once for every value of its variables and cited at its instances.
The HTTP server's program is checked with `classify` as its endorser.

A theorem proved once shows noninterference. Two runs whose inputs and oracles agree on
everything visible at the observer's label produce results, events and exits that agree at that
label, unless an endorser returned different values to the two runs. Every Core term terminates,
so the theorem also covers leaks through termination, and it says nothing about time.

An endorsement lets one function, the endorser, return results with a lower label than its
arguments. A call whose arguments are at most a declared label returns results with a second,
lower label, and it may be made only where every test before it is on data of the least label.
Any `mp def` may be an endorser, and a generated parser is declared one in the same way.
`mp policy p := base endorse f from ℓ to ℓ' because "…" by thm` declares the endorsement with
its reason and the theorems that justify it, and a policy that lists an undeclared endorsement is
refused. An endorsement for confidentiality is a declassification, which is the same rule.

The checker checks that the reason is given, that the endorsement lowers a label, and that each
cited theorem is proved and mentions `f` or a function `f` calls. Whether the reason and the
theorem justify trusting the results is the user's to judge, so `#mp_endorsements` lists every
endorsement of a policy with the checks that use it, and `#mp_report` lists those a program's
check uses.

The key-value server checks with its
input buffer untrusted and its store trusted because its requests pass through the generated
parser, and a variant that stores or writes a raw input byte is rejected with a message that
names the flow.

A constant-time mode bounds the label of every test and loop condition, and its theorem says that
the instrumented semantics counts the same steps in two runs that differ only in secrets. The
theorem is about the source and says nothing of the compiled code. The checker also refuses an
index or a divisor that depends on a secret, which no theorem covers. What is not built is listed
in [../open-claims.md](../open-claims.md).

## Format descriptions

Many errors in programs that read untrusted input are in hand-written parsers, or in two parsers
that read one message differently, so a binary message is described as data and its parser and
writer are given by the description. A
format description is a Lean value of the inductive type `Fmt`. It is built from unsigned
integers of a fixed width and byte order, byte strings of a fixed length, constants, ignored
bytes, records as nested pairs, byte strings and repetitions with a length or count prefix and a
static bound, nested messages with a length prefix whose bytes hold exactly one value, and tagged
unions. The arms of a union are tried in order, so with two arms of the
same tag the first one is used for parsing and writing alike. The values of every description
are those of one inductive type `Val`, and a Millipede data type is related to a description by an
abstraction function into `Val`.

The meaning of a description is three Lean functions over byte lists, which the kernel reduces. The
parser reads a value from the front of the input and returns it with the bytes left over, the
writer gives the bytes of a value, and the validator returns the bytes the parser would leave
without building the value. Every description has a static bound on the bytes of a value, so an
unbounded format cannot be described. The following theorems are proved once for every
description:

- parsing the bytes of a value, followed by any bytes, gives back the value and those bytes;
- the bytes of a value are within the static bound, and a parse consumes as many bytes as the
  value's bytes;
- when the description is canonical, a parse consumes exactly the bytes of the value it returns,
  so no two byte strings mean the same value;
- the validator accepts exactly the inputs the parser accepts and leaves the same bytes.

A description is canonical unless it contains ignored bytes, which may hold anything when read.

Millipede code over byte slices parses, writes and checks every leaf form: integers of one to
eight bytes, byte strings of a fixed length or with a length prefix, and constants and ignored
bytes of any length. A parser takes the position by `&mut` and returns true exactly when
the model's parser accepts the bytes from the position, and then its contract gives the position
after the value and the value. A writer writes exactly the model's bytes at the position and
leaves every other byte of the buffer unchanged. A validator returns true exactly when the model's
validator accepts, without building the value.

The code for a whole message is generated. The programmer writes a Millipede structure and one
description that names the field each part of the message fills, and the command `mp format f
for T := (…)` checks the description against the structure's fields and their types. It then
defines the description `f`, the abstraction `T.toVal` from the structure into `Val`, and the
functions `T.parseAt`, `T.writeAt` and `T.validAt`, each a sequence of calls to the leaves, the
structures nested in it and loops over repetitions. The command proves each function's contract
against `f` and its obligations, by tactics that walk the description and apply lemmas proved once
for every description, and if a proof fails it stops and leaves no declaration behind. The
key-value request, whose three arms share the field `key`, is described this way:

```lean
mp format reqFmt for KReq :=
  (id : uint 2 big,
   op : union 1 big
     | 1 => (key : keyFmt)
     | 2 => (key : keyFmt, val : valFmt)
     | 3 => (key : keyFmt))
```

The contracts prove that the code agrees with the generated description and abstraction, so the
step from the text the programmer wrote to `f` and `T.toVal` is trusted generator code, which the
tests compare with descriptions written out by hand. A writer requires only that each byte string
is within its bound, and it writes `Fmt.write f (T.toVal v)`, so an integer too wide for its bytes
is written truncated and does not parse back; every value a parser returns can be written back
unchanged. The key-value server's request parser and response writer are generated, and the
server is proved to refine an abstract key-value store: for every oracle its trace is the reads, a
write of the store's response to each request that `Fmt.parse` decodes from the input, and the
exit, with status 1 at the first malformed request (Tests/KVRefine.lean).

A reader of one field reads a field from the bytes of a message without reading the rest. The
command `mp format read T x.y` generates `T.read_x_y`, which skips the fields before the field and
then reads it. A field of fixed width is skipped by a check of room, and a nested message or a
byte string by its length. The reader's contract says that whenever `Fmt.parse` accepts the bytes,
the field it read is the part of the parsed value at the field's path.

The cost of handling a message is bounded from its description. `Fmt.parseSteps`,
`Fmt.writeSteps` and `Fmt.checkSteps` bound the static cost of the generated parser, writer and
validator under the cost model that charges one for each construct, and `mp format steps T` checks
the bounds of the code of `T` in the kernel.

A server built on generated code gets its trace from a theorem proved once. Its protocol gives,
for its state and the input left, the bytes of the response and the input after the request, and
its machine reads the input and then writes one response for each request. A program whose step
meets `Serve.StepSpec` refines the machine for every oracle, and the handler's contract follows
from those of the generated parser and writer, so a new server proves only its own handler. What
is not built is listed in [../open-claims.md](../open-claims.md).
