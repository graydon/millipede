# Lifeboat

This directory holds what a rewrite of Millipede in a new, empty repository starts from, which is
the design, the owner's decisions, and the owner's rules for writing and working.

| file | contents |
|---|---|
| `DESIGN.md` | the design: the language, the embedding, modules and declarations, the compiler, the correctness theorem, targets, trust, the repository's layout |
| `DECISIONS.md` | the owner's decisions that the rewrite keeps, each with its reason |
| `STYLE.md` | how prose and Lean are written, with rewritten examples |
| `WORKING.md` | the hard rules, the gate, how work is planned and handed to agents |
| `style/` | the style references, which are the owner's Rust reference manual, three approved design documents and a worked example of readable Lean |

`DESIGN.md` and `DECISIONS.md` are normative. The three sample design
documents in `style/` are there for their prose, and where their
content differs from `DESIGN.md`, `DESIGN.md` is right.

`style/rust-reference-sample.texi` is the owner's own manual, marked all rights reserved. It is
excluded from git here and is not to be committed or quoted at length in the new repository.
