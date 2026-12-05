# Messages

This part of the reference lists the messages a programmer is most likely to meet, by the start of
their text, with what each means and what to do about it. Most of them are checked by a
`#guard_msgs` test in one of the files named before each group's table.

## Proofs left open

These are information messages, not errors. The function is defined, but a proof is missing, so
the program cannot be compiled until it is given with `mp prove`. The tests are in
`Tests/Tutorial.lean`, `Tests/Contracts.lean`, `Tests/LoopSafe.lean`, `Tests/ProgramInv.lean` and
`Tests/Driver.lean`, `Tests/AutoHints.lean`, `Tests/EnsuresEvents.lean`.

| message | meaning |
|---|---|
| ``the obligations of `f` were not discharged automatically; prove them with `mp prove f.safe := …` …; left: …`` | `f.SafeGoal` exists and `f.safe` does not. The goal after `left:` is what could not be shown from the hypotheses above it. Add to the precondition, pass a lemma with `mp_auto [L]`, or write the proof. |
| ``the contract of `f` was not proved automatically; prove it with `mp prove f.spec := …` …`` | the same for the contract, `f.SpecGoal` |
| ``the contract of `f` was not proved automatically: a loop needs an invariant … Prove it with …`` | the postcondition is not kept by an iteration of the loop. Write the invariant in the proof that the message prints. |
| ``the contract of `f` was not proved automatically: a loop needs an invariant (… the carried value and the world …) … `mp_auto invariants` …`` | the same for a contract about events. The invariant is a function of the counters, the loop's state and the world, and states the events so far after `history` (`Tests/EnsuresEvents.lean`). |
| `` `p.reach` is not generated: … `` | `step` has a contract about events, but `init` has a contract that is not about events or a precondition, or `init` returns through a reference; or the contracts did not give it, and the goal left is shown |
| ``hint: a goal about an arena's cells in use usually needs the keys held in the invariant …`` | add `KeyStack` or `Holds` to the invariant, as described in [library.md](library.md) |
| ``hint: the attempt ran out of its budget `mp.autoSafe.maxHeartbeats` …`` | the attempt costs more with each variable in scope and each read of one. Raise the option for this function, or move a loop or a branch into an `mp def` of its own. Lean's `maxHeartbeats` does not apply. |
| ``hint: the borrow `(a[i], a[j])` takes two cells of one array …`` | the goal `False` is left of the obligation that the two indices differ. Require `i ≠ j`, or test it before the borrow. |
| `` `p.inv_init` was not proved automatically ``, `` `p.inv_step` was not proved automatically `` | the program's invariant is not established by `init`, or not kept by `step` |
| `` `p.safe` is not generated: `g.safe` must be proved first `` | a function of the program has open obligations |
| `` `p.safe` is not generated: `g` has a `requires`; give the program an `invariant` under which it holds `` | `step` has a precondition that the program cannot show without an invariant |
| `` `p` is proved safe only for 64-bit sizes, as `p.safe64`, and is compiled only for such targets: `g` requires `Word.max = 2^64 - 1`, through `g` → `h` `` | the program's proof needs the target's largest size, and the chain of `requires` leads to the function `h` that needs it (`Tests/Widths.lean`) |
| `` `f.safe` was proved with the contract's loop invariants `` | the invariants given for the contract also proved the obligations |
| `mp_auto: a goal is left: …` | `mp_auto` did not close the goal. Pass lemmas, or continue by hand. |
| `` `f.spec` is already proved `` | an `mp prove` of something the automatic attempt proved. Delete it. |

## Definitions and calls

The tests are in `Tests/MpDef.lean`, `Tests/MpDef2.lean`, `Tests/Usability.lean` and
`Tests/Contracts.lean`, `Tests/FailedDefs.lean`, `Tests/LoopBounds.lean`.

| message | meaning |
|---|---|
| ``unknown function `g` (not an earlier `mp def` or `mp extern`)`` | a function may call only functions defined before it |
| `` `g` was not defined because of the error above `` | the definition of `g` failed. Fix that error first. |
| `` `g` was not defined because of the error at its `mp def` `` | the same, from `mp program` |
| `` `f` has no normal form (declared under `set_option mp.normalForm false`), so `g` cannot have one … `` | a caller of such a function must be declared under the same option. Its contract, `g.spec`, needs the normal form too. |
| `` `f` expects 2 argument(s), got 1 `` | a call has the wrong number of arguments |
| ``parameter `p` of `bump` is `&mut Pt`: pass `&mut p` for a place `p` `` | a reference parameter needs a reference argument |
| `` `f` takes its arguments by value; drop the `&` `` | a value parameter got a reference |
| ``a slice is passed by reference: `&[UInt8; n]` or `&mut [UInt8; n]` `` | an operation of `mp interface` declares a slice parameter by value |
| ``the operation `fill` of `Weigh` takes `s` as a mutable slice `&mut [T; n]`, but `lenW` takes it as a shared slice `&[T; n]` `` | an `mp implementation` gives an operation by an `mp def` that takes a parameter otherwise than the operation does |
| ``a string (`Bytes`) can only be passed to an extern …`` | an `mp def` cannot take or return a string. Choose the string at the extern's call, or pass a byte slice. |
| ``a function with `ensures` cannot have a parameter named `result` …`` | `result` names the returned value in `ensures` |
| ``a function with `ensures` cannot have a parameter named `exited` …`` | `history`, `events` and `exited` name the events of the call in `ensures` |
| `unsupported syntax in `mp def`` | a term that is not a form of the language |
| ``deriving Data: …`` | the type cannot be laid out, for the reason named |

## Types

The tests are in `Tests/MpDef.lean`, `Tests/MpDef2.lean` and `Tests/Bytes.lean`.

| message | meaning |
|---|---|
| `type mismatch: expected Bool, but this has type UInt64` | an expression has the wrong type |
| `equality is only available on UInt64, usize, UInt8, Bool and enums, not …` | `==` on another type, such as a structure |
| `` `+` needs UInt64, usize or UInt8 operands, but this has type Bool `` | arithmetic on another type |
| `shifts of UInt8 are not in the language …` | widen with `.toUInt64`, shift, and narrow with `.toUInt8` |
| ``cannot infer the Result type of `ok`; add a type ascription …`` | write `(ok a : Result ε α)` |
| ``missing arm for `E.c` ``, ``duplicate arm for `E.c` `` | a `match` needs exactly one arm per constructor |
| `` `S` has no field `z` ``, ``missing field `y` `` | a field name is wrong, or a structure literal lacks a field |
| `` `S` is sealed (its constructor is private to its module): it cannot be built here `` | a sealed structure, such as an arena key, is built or written outside its module |

## Places, references and linear values

The tests are in `Tests/Tutorial.lean`, `Tests/MpDef.lean`, `Tests/MpDef2.lean`,
`Tests/LoopRef.lean`, `Tests/Lib.lean` and `Tests/Sugar.lean`.

| message | meaning |
|---|---|
| `` `Slots` have no checked forms … `` | use `put`, `take` and `s[i]`, or an arena's checked operations |
| ``use of `k` after it was moved (a linear value is used once)`` | a linear value was used again after it was given away |
| ``the linear value `k` of type T is not consumed on every path; a linear value must be used exactly once …`` | a linear value was dropped on some path. Consume it, store it or free it. |
| ``the two branches leave `k` in different states; a linear value must be used the same number of times on every path`` | every path must use a linear value the same number of times |
| ``cannot copy the linear value … out of a place …`` | move a whole variable, or `take` it out of `Slots` |
| `` `d` is used here while an overlapping place is borrowed with `&mut` by `r` … `` | while an exclusive borrow is live, use the place only through it |
| `` `x` is written here while an overlapping place is borrowed with `&` … `` | a shared borrow allows only reads |
| ``cannot assign through the shared reference `p` `` | the parameter or borrow is `&`, not `&mut` |
| `` `x` is not mutable: declare it with `let mut` … `` | only a `let mut` variable or an `&mut` reference can be assigned |
| ``cannot write `x` here: it is bound outside the current block …`` | write the assignment as a statement, not inside the value of a `let` |
| `` `p` shadows the reference `p`; choose another name `` | a reference cannot be shadowed |
| ``the slice `a[lo:hi]` is written `a[lo...<hi]` `` | a slice is written with the range `lo...<hi` |
| `` `&mut` needs a place; a call's value can only be passed by a shared reference `` | a call's value is held in a temporary, which only `&` can borrow |

## Cursors

The tests are in `Tests/Cursor.lean` and `Tests/CursorParam.lean`.

| message | meaning |
|---|---|
| ``cannot assign `s` while the cursor `rest` over it is in scope: write through the cursor`` | the slice under a cursor is written only through the cursor |
| ``a cursor only narrows: assign it a part of itself, `rest := rest[a...<b]` …`` | a cursor is assigned only a part of itself, or narrowed with `advance` or `truncate` |
| ``the bounds of the cursor `rest` change only by narrowing it`` | the hidden bounds `rest.lo` and `rest.hi` cannot be assigned |
| ``the cursor `rest` is a view of a slice and has no value of its own …`` | pass a cursor as `&rest`, or read its length or elements |
| ``the cursor `m` does not narrow: bind it with `let mut` to narrow it`` | a cursor bound with `let` from a view result is read-only |
| ``the cursor `m` does not narrow: bind it with `let mut` to pass it as `&mut` `` | only a cursor bound with `let mut` is passed to a cursor parameter |
| ``a cursor parameter narrows the caller's cursor: write `&mut cursor [T; n]`, or take the slice `&[T; n]` …`` | a cursor parameter is always `&mut`, and a function that only reads a cursor takes a slice |
| ``parameter `rest` of `skip` is a cursor: pass `&mut x` for a cursor `x` …`` | a cursor parameter takes a caller's cursor, not a slice |
| ``a result `view s` is a view of a slice or cursor parameter `s` `` | `view` names a parameter of the function |
| ``the result is a view of `s`: return a cursor over `s` `` | the cursor returned as a view is over another slice |
| ``the argument of `s` in this call is a slice variable or a cursor …`` | the caller receives a view as a cursor over the argument it passed, which must have a slice under it |
| `` `s.toList` is the list of a byte slice's elements; `s` is a slice of UInt64 `` | `toList` in a contract is defined for byte slices and cursors |

## Capabilities and handles

The tests are in `Tests/Tokens.lean`.

| message | meaning |
|---|---|
| ``…`f` calls the extern symbol "write", which needs the capability `Fs`, but holds no `Fs` token …`` | the function reaches a symbol of a class it holds no token of, perhaps through a callee or an extern declared without a token. Take a token as a parameter. |
| ``the parameter `fs` of `fsWrite` is a token: pass `&t` for a token `t` of the capability `Fs` `` | the extern requires a token of that class at this position |
| `` `Millipede.Lib.Cap` is sealed (its constructor is private to its module): it cannot be built here `` | a token cannot be made in Millipede code. A program receives its tokens at `init`. |
| ``the extern symbol "sym" does not belong to the capability `C`, whose symbols are … `` | an extern may require only a token of a class that governs its symbol |
| ``the symbol "sym" already belongs to the capability `C` `` | a symbol belongs to at most one class |
| ``type mismatch: expected Log clean, but this has type Log dirty`` | an operation of a handle was applied in the wrong state |
| `` `init` must take no parameter, or only tokens of capability classes … `` | the parameters of `init` are the program's grant, so they must be tokens |
| `` `init` takes its tokens by value: `fs` is a reference `` | write `(fs : Fs)`, not `(fs : &Fs)` |

## Blocks and loops

The tests are in `Tests/DoNotation.lean`, `Tests/MpDef.lean` and `Tests/Sugar.lean`.

| message | meaning |
|---|---|
| `the upper bound of a loop must be a size expression …` | write a literal, a constant, `s.len`, arithmetic of those, or `min e N` |
| `an inclusive upper bound must be below 2^64 - 1 …` | the counter would wrap around |
| ``the loop range `lo...hi` is written `lo...<hi` `` | a loop runs over `lo...<hi` or `lo...=hi` |
| ``the counter `i` shadows the variable `i`, which the loop body assigns …`` | rename the counter |
| ``the loop body must not move a variable bound outside the loop …`` | a loop may run any number of times |
| ``the loop condition must not move or borrow anything, but it uses `x` that way`` | the leading `if c then break` moves a linear variable |
| ``the value of this statement (of type T) would be discarded …`` | bind it with `let _ := …`, or make it the last statement |
| ``unreachable: a statement after `return` in the same block`` | delete the statements after `break`, `continue` or `return` |
| ``… is not supported in `mp def` …`` | a form of Lean's `do` notation outside the language, such as `while`, `try`, `←` or `unless` |
| ``this statement and the rest of its block translate to … nodes, more than the limit of 100000 …`` | split the function into smaller ones |

## Quantities

The tests are in `Tests/Units.lean`.

| message | meaning |
|---|---|
| `` `<` needs quantities of the same unit, but the operands are Q byte … and Q KiB … `` | convert one operand with `.to` |
| `type mismatch: expected Q KiB, but this has type Q byte …` | convert with `.toFloor` or `.toCeil` |
| ``type mismatch: expected UInt64, but this has type Q byte …`` | take the count with `.val` |
| ``cannot convert Q byte (dimension Size) to Q ns (dimension Time) …`` | a conversion stays in one dimension |
| `` `.to KiB` would round … `` | use `.toFloor` or `.toCeil` to go to a coarser unit |

## Generic code

The tests are in `Tests/Generic.lean`, `Tests/Modules.lean` and `Tests/Brands.lean`.

| message | meaning |
|---|---|
| ``cannot infer the variable `A` of the generic `f` …`` | give it by name, `f (A := e) args` |
| ``cannot instantiate `f`: its hypothesis … is neither in the context nor decided`` | the instance violates the function's hypothesis, or the caller must assume it |
| `type mismatch: expected B.K, but this has type A.K` | a key of one arena given to another |

## Compiling

The tests are in `Tests/Driver.lean`.

| message | meaning |
|---|---|
| ``refused: `p.safe` is not proved. … Missing: …`` | prove what the message names |
| ``refused: `p.safe` depends on [sorryAx] …`` | the proof is incomplete or has errors |
| `unknown target 'arm65' (known: x64-linux)` | `mpc --target` or `MP_TARGET` names no target |
| ``compile refused `p`: …`` | the compiler cannot translate a construct of the program, named in the message |
| ``compile: the unit u is proved safe only for 64-bit sizes, and the target t has 32-bit sizes: …`` | the program has only `p.safe64`, and the message names the chain of `requires` that needs 64-bit sizes (`Tests/Widths.lean`) |
| ``refused: `p.safe64` is not a proof of `p.Safe` at the widths of the entry`` | an entry claims widths that its proof does not cover |
| `module m: the stack of [f] exceeds 2^47 bytes` | a function of module `m` uses more than 2^47 bytes of stack, counting the stacks its imports record, so its contract could not place its blocks; shrink the frames or data blocks along its deepest chain of calls (`Tests/Sep/Modular.lean`) |
| `module m: function f uses c bytes of stack, above its static bound of b bytes` | the stack that the compile of a part of module `m` records for function `f`, rounded up to whole words for an export, exceeds the static stack its source allows, the member's stack under its imports' declared stacks or the root's bound, which the part's contract promises; report it, because the frame the register allocator laid out is larger than the source counts (`Tests/ModSrcL.lean`) |
| `module m: the register allocation does not keep each argument of [f] in its C argument register at entry` | an x64 export `f` of module `m` takes at most six argument words, and the allocator placed one of them elsewhere at entry, because the register was not free for the parameter, or the entry reads a word that the source does not record, so a caller that passes the words in C's argument registers would not enter it (`Tests/ModuleEntryPins.lean`, `Tests/Sep/Modular.lean`) |
| `module m: the result of export f has padding` | function `f` of module `m`, which another module calls, returns in at most two words a type with padding bytes, such as a struct of a byte and a word, which could differ between placements of its stack; return a type whose fields leave no gap (`Tests/ModulePadded.lean`) |
| `module m: the result type of export f is not given` | the function table handed to the split does not define `f`, so its result type cannot be checked for padding |
| `modules: the optimised functions [f] need more stack or more words than their source functions, which the modules that import them assume` | the Core passes gave export `f` a larger Core stack charge than its source definition, or keep in words a parameter or result that the source does not, or one of the tables does not define `f`; a module that imports `f` counts its source's stack, so keep `f` from the inliner or shrink what was inlined into it (`Tests/ModuleExportStack.lean`) |
| `modules: the recorded stacks of [f] do not hold the blocks of their source functions, which the modules that import them set up` | a module that imports `f` sets up the block of `f`'s source for each call, and the stack that the compile records for `f` is smaller than that block, or the source table does not define `f` (`Tests/ModuleExportStack.lean`) |
