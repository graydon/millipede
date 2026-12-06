# Open claims

A claim is a statement the library needs but has not proved. It is written in Lean as a
definition `def Foo.Statement : Prop` with no proof, so a theorem that rests on it takes it as a
hypothesis and the dependence is visible in the theorem's type.

Each area lists its open claims in its own file here, such as `link.md` for `Millipede/Link/`.
A claim is one list item, which gives its full Lean name in backquotes, what it says, what blocks
its proof and, when there is one, the test that checks it on an example.

```
- `Millipede.Link.Placeholder.Statement`: what the claim says. Blocked by what is missing.
```

`scripts/audit.sh` lists every definition of the library whose name ends in `Statement` and
whose type ends in `Prop`, and it fails when one is missing from these files or when these files
name a claim the library does not define. A claim that is proved is deleted from its file in the
same change that proves it.
