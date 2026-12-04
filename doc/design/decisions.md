# Decisions

The log of decisions about Millipede's design and the way it is built: the owner's decisions and
stated preferences, and the choices written into the signed-off plan. Read top to bottom. Each
entry gives the context, the decision and its consequence.
New entries are appended with the next number. Where the code differs from a decision, see
[deviations.md](deviations.md).

Part of the design ([index](README.md)).

### 1. Sequential only

- **Context.** Concurrency multiplies proof effort and attack surface (races, time of check/use).
- **Decision.** Sequential only; no threads (doc/design/goals.md).
- **Consequence.** Participants are modules, the outside world or other processes ([protocols.md](protocols.md)).

### 2. Modules in Lean

- **Context.** A module system in the object language would duplicate Lean's records and need its own metatheory.
- **Decision.** Modules entirely in Lean, with monomorphisation and no run-time dispatch (doc/design/modules.md).
- **Consequence.** Every instance has its own code; no separately compiled generic code. As built: definitions under `variable` binders, instances by application (decision 29).

### 3. One storage primitive

- **Context.** Arenas need run-time occupancy; one primitive keeps the refinement proof small.
- **Decision.** Typed arenas over one `Slots` primitive; no untyped region yet (doc/design/arenas.md, Slots).
- **Consequence.** `Pool` and `Bump` are Millipede code over `Slots` ([arenas.md](arenas.md), Slots).

### 4. Typestate on owned values

- **Context.** A `&mut H s` that changes `s` needs more than linearity.
- **Decision.** Typestate changes only on owned values (doc/design/protocols.md).
- **Consequence.** Built for handles, with tokens `Cap c` (Tests/Log.lean).

### 5. Position-independent code; optimisation late

- **Context.** Load-time relocation enlarges the loader models; optimisation multiplies proofs.
- **Decision.** Position-independent code only; no optimisation beyond a fixed short list (doc/design/compiler.md, The shape of the generated code).
- **Consequence.** Scalar promotion is the exception (decision 20).

### 6. ABI subset

- **Context.** The whole C ABI is large and platform-specific.
- **Decision.** ABI subset: 8 integer-class parameters, one result, no callbacks (doc/design/world.md).
- **Consequence.** Not built; the C calling convention is part of the world in [the roadmap](../roadmap.md).

### 7. Only our linker is verified

- **Context.** Relocatable objects for C programs go through a system linker.
- **Decision.** Relocatable objects trust the system linker; only our own `link` is verified (doc/design/targets.md, Object formats and loaders).
- **Consequence.** Built as `Compile.objects`, which tests link with GNU ld and ld.lld.

### 8. `bv_decide` only for encodings

- **Context.** `bv_decide` adds `Lean.ofReduceBool` to the trusted base.
- **Decision.** `bv_decide` allowed for encoding lemmas only (doc/design/trust.md).
- **Consequence.** Also a hard rule in CLAUDE.md; `#audit` validates the axioms it introduces.

### 9. Weakest world model by default

- **Context.** A model stronger than reality makes theorems false about the real system.
- **Decision.** World models default to the weakest assumption; anything stronger is a ledger entry (doc/design/world.md).
- **Consequence.** Platform bindings are part of the world in [the roadmap](../roadmap.md).

### 10. Units: dimension tags with scales

- **Context.** Systems code mixes magnitudes of one dimension far more often than it multiplies dimensions.
- **Decision.** Units are dimension tags with scales, erased by the elaborator (Core sees `U64`); no dimension algebra and no unit polymorphism at first (doc/design/units.md).
- **Consequence.** Built as `mp dimension` and `mp unit` ([units.md](units.md)); see decision 17.

### 11. Protocols across steps by refinement

- **Context.** A typed token cannot comfortably span reactor steps (the root's type is fixed).
- **Decision.** Protocols that span reactor steps are stated as refinement of a machine, not as typestate; typestate is for handle lifecycles (doc/design/protocols.md).
- **Consequence.** Built as machines and `Program.Simulation.refines` ([protocols.md](protocols.md)).

### 12. Global types only where we own every role

- **Context.** Against an uncontrolled peer only one side can be guaranteed.
- **Decision.** Global types assume we own every role (privilege separation); against an uncontrolled peer only one-sided conformance is claimed (doc/design/protocols.md, Global types).
- **Consequence.** Not built; global types are in [the roadmap](../roadmap.md).

### 13. Derived parsers

- **Context.** Hand-written parsers are where parser differentials come from.
- **Decision.** Parsers of untrusted input are derived from format descriptions; hand-written ones are the exception and are listed by `#audit` (doc/design/security.md, Format descriptions).
- **Consequence.** Built as `mp format` ([security.md](security.md)).

### 14. No wrapping arithmetic on sizes

- **Context.** Wrapping is defined but on a size, index or budget it is usually a bug.
- **Decision.** Arithmetic on sizes, indices and budgets uses the plain obligated or the checked forms; wrapping there is audited (doc/design/obligations.md).
- **Consequence.** The library uses plain `+`; `#mp_report` lists wrapping indices (deviation 7). Cited in code as "doc/design/decisions.md (decision 14)".

### 15. References are machine pointers

- **Context.** Copy-in/copy-out would make the compiled code's cost differ from what the source suggests and hide aliasing questions instead of proving them away.
- **Decision.** References (`&`, `&mut`, slices, pair borrows) are real machine pointers; never copy-in/copy-out. The value semantics treats a `&mut` borrow as a lens; the refinement theorem justifies the pointer.
- **Consequence.** `lower` turns borrows and reference arguments into pointers (`lowerM_sound`); the differential suite's aliasing harnesses catch seeded copy-instead-of-pointer bugs.

### 16. The forms of partial operations

- **Context.** Overflow should be visible at the operator, and the plain spelling should be the one that is right for sizes, indices and budgets.
- **Decision.** The plain form of a partial operation carries the obligation that it is defined and compiles to the plain instruction; the `?` form is checked and returns a `Result`. Plain `+ - *` carry the obligation that the result fits, `+% -% *%` wrap, and `+? -? *?` are checked. Plain `/ %` carry the obligation that the divisor is not zero, and `/? %?` are checked. Plain `a[i]` carries the obligation that the index is in range, and `a[i]?` is checked. A scale conversion `.to` carries the obligation that the product fits, `.toWrap` wraps, and `.to?` is checked. A named operation keeps a `!` only when a plain name with another meaning exists, as `alloc!` beside the checked `alloc`.
- **Consequence.** [obligations.md](obligations.md), [units.md](units.md); Millipede/Meta/Overflow.lean.

### 17. Units are declared

- **Context.** Units should be the program's own vocabulary, not a fixed list.
- **Decision.** Units are declared dimensions with scales: `mp dimension D`, `mp unit u : D := k`; the standard ones are a library (Millipede/Lib/Units.lean).
- **Consequence.** [units.md](units.md).

### 18. Proof burden: a signal, not a gate

- **Context.** The plan set a target (user-written proof text within about twice the program). Measured programs vary.
- **Decision.** The target is a signal of where library lemmas, automation or types need work. Larger multiples are acceptable; around 50:1 would be overwhelming and is the point at which to stop and fix the library.
- **Consequence.** Reviews measure it ([../measurements.md](../measurements.md)); no gate fails on it.

### 19. One calling convention, the platform's C ABI

- **Context.** A convention of Millipede's own needs a stub at every boundary with C and a second set of call proofs next to those of C calls.
- **Decision.** Every call uses the target's standard C calling convention: one argument word per parameter, a reference or an owned aggregate passed as an address, a result of one or two words that fits in frame slots in registers and a larger result of a call with reference parameters through a result pointer, and each activation's data in a block of its own stack frame.
- **Consequence.** [compiler.md](compiler.md), Representations and passes; the root lives in `main`'s block, and the stack bound `p.stackOwn` counts every block.

### 20. Never-borrowed small values in frame slots, decided in `lower`

- **Context.** Every value lives in byte memory unless promoted; register allocation has nothing to allocate without promotion, and every later construct meets the location kinds. In Flat, addresses are untyped arithmetic, so a later mem2reg pass would re-prove the lowering's invariant.
- **Decision.** A never-borrowed value of at most four words whose shape has no array or `Slots` is kept as its byte representation in consecutive frame slots, decided at Core from what the borrow checker computes . `Data.repr` stays the only encoding.
- **Consequence.** Built in stages; what stays in memory is listed in doc/open-claims.md. [compiler.md](compiler.md).

### 21. One pipeline

- **Context.** Two lowerings, two loops and two encodings would double the proofs.
- **Decision.** One lowering through memory, one loop, one encoding; the slower code this gives simple programs is accepted (decision 20 recovers it).
- **Consequence.** `Millipede.compile_sound` is the one headline theorem.

### 22. Terms are built by the elaborator, not reified

- **Context.** Elaborated Lean terms are messy (instances, `OfNat`, `Decidable` proofs).
- **Decision.** Not chosen: extracting the term from plain Lean (reification). `mp def` builds the term and proves `⟦f.exp⟧ = f`.
- **Consequence.** [embedding.md](embedding.md), From syntax to term.

### 23. Honest open claims

- **Context.** A weakened or vacuous theorem misleads more than an open one.
- **Decision.** Never weaken a theorem to get it through. A claim that cannot be proved is stated as `def X.Statement : Prop`, listed in doc/open-claims.md and checked by `scripts/check/audit.sh`.
- **Consequence.** CLAUDE.md "Hard rules".

### 24. Mop up

- **Context.** Agents add new paths next to old ones; reading and re-proving redundant Lean wastes their time.
- **Decision.** When a stage makes earlier code, proofs, tests or docs redundant, it deletes or merges them before its gate; keeping an old path needs a reason in doc/open-claims.md. Each review checks for leftovers.
- **Consequence.** CLAUDE.md "Hard rules"; [../roadmap.md](../roadmap.md) "Standing rules".

### 25. Cycle time and size are standing work

- **Context.** "Otherwise the whole effort will collapse under its own weight."
- **Decision.** Push on build/test cycle time and on code size and redundancy regularly: profile builds and tests, keep a cheap quick-test tier, run a size/redundancy pass between phases.
- **Consequence.** `scripts/quick.sh`; [../roadmap.md](../roadmap.md) "Standing rules".

### 27. Core and Std only

- **Context.** Mathlib is large and slow to build; the project needs little of it.
- **Decision.** No Mathlib; core and Std only (the plan allowed Batteries; none is used). Revisit if proofs need it.
- **Consequence.** CLAUDE.md, "Toolchain".

### 28. `mp def` bodies in Lean's `do` notation

- **Context.** Statement forms of Millipede's own, such as `for i < N, acc := init while c do body`, cannot be read by newcomers: "I can't just glance at it and know what it's doing … there's so much novelty we're hitting normal users with that a hard-to-read loop form seems like needless pain."
- **Decision.** Bodies are written in the spelling of Lean's `do` notation, with Millipede's meaning: one loop form `for i in lo...<hi do` / `for i in lo...=hi do` (Lean's range notation; bounds given by the user; the body assigns the outer `let mut` variables it needs, no accumulator shorthand, no `while` clause), `break` and `continue` (innermost loop), early `return` anywhere, `let`, `let mut`, reassignment `x := e` and place assignment `p.x := e`, `a[i] := e`, `if`/`else if`/`else`, `match`. Unbounded `while`/`repeat`, `try`/`catch`, `←` and `for` over anything but a range are refused, each with a message. No other spellings are accepted as aliases. The owner's caveat: "if it goes sideways while you're working on it, back off and do it by hand. don't go down a bottomless rabbit hole trying to reuse lean's parser if it won't work well."
- **Route taken.** Lean's own `do` parser (the spike parsed `p.x := 5` and `r.f.g := e` as reassignments of a dotted name, `a[i] := v`, `a[i].f := e`, `s[i]! := v` as reassignments to a pattern, `&mut`, `+!` and `requires`/`ensures` without conflict); Millipede's elaborator walks the `doElem` nodes (Meta/Elab.lean, `elabSeq`, `elabFor`; the node kinds are listed there) and Lean's `do` elaborator is never called. Core, the compiler and their proofs are unchanged: `if c then break` leading a body is Core's loop condition, other jumps are carried flags and the rest of a block is placed on the paths that reach it, so the spelling does not change the image.
- **Consequence.** [language.md](language.md) "Statements"; [../reference/surface.md](../reference/surface.md) (statement forms, loop invariants by hand); [../guide/tutorial.md](../guide/tutorial.md); Tests/DoNotation.lean, Tests/Differential/DoFuncs.lean.
### 29. Modules are checked Lean terms, not templates

- **Context.** A module written as a syntax template (`mp module M (params) where … mp end`, re-elaborated per `mp instance I := M args`) is checked and proved only per instance. The owner: the module system "doesn't actually use checked Lean terms and types for modularity", to be fixed "before it becomes a big thing".
- **Decision.** Generic code is ordinary Lean under `variable` binders: every declaration `mp def` generates is one Lean term over the variables, proved once; `deriving Data` covers parameterised structures and enums; interfaces are Lean structures of Core functions, normal forms and contracts (`mp interface`); implementations are values (`mp implementation`); instances are applications. There is no template mechanism (`mp module`, `mp end`, `mp instance`, `@[mp_interface]`).
- **Route taken.** Core, `compile` and `compile_sound` see only closed programs, so generic code needs no change to them.
- **Consequence.** [modules.md](modules.md); Millipede/Meta/Iface.lean, Millipede/Lib/Alloc.lean, Pool.lean, Bump.lean, Millipede/Top/Requests.lean, Tally.lean; Tests/Generic.lean, Tests/Modules.lean.

### 30. Liveness-aware registers: a register's role may change within a function

- **Context.** Without role flexibility every machine register has one role for the whole program (location register, scratch, return, system-call or division register), every location register is callee-saved, and each call saves all `min k G` of the callee's low locations whatever is live (saves and restores 5.6% of x64 harness instructions). The owner: normal register allocators "allow incoming and outgoing registers to get reused during the body of a function for other purposes"; registers "change the variable they're holding at different points throughout a function. this is why there are live range calculations". (The allocator shares a location among non-overlapping live ranges; role flexibility is what the decision adds.)
- **Decision.** Liveness-aware caller-saved registers on both targets, in five steps: (S1) the allocator emits a live set per program point and the checker validates it, the per-position relation speaking only of live locations; (S2) the selection relation requires agreement only on live locations; (S3) a call saves only the location registers live after it; (S4) calls, system calls, division, shifts and result delivery each destroy a stated set of registers per ISA (in the convention record), the checker rejects a live location in a destroyed register, and return, argument, system-call and division registers become locations for values not live across those points; (S5) measure, choose the register lists and `k` per target. Scratch registers selection needs at every instruction stay reserved. One allocator and one checker proof for both ISAs; no moves inserted, no live-range splitting (deferred). Allocation is mandatory: when the checker refuses an allocation or the selector refuses the allocated program, `compile` fails with an error that names the refused functions, and there is no path without allocation (owner, 2026-11-28).
- **Route taken.** S1–S4 are built and proved. S1–S3: the live sets are validated by `RegAlloc.check` itself, run on the program against itself with identity maps (`RegAlloc.Live.of`), whose soundness (`lockOfCheck`) is the self-simulation up to dead locations (`Live.flex`); `Sel.pkg` relates the machine to a state so related; the call block saves `Live.callKeep`. 
- **Consequence.** [compiler.md](compiler.md), the backend paragraph; Millipede/RegAlloc/Live.lean, Target/SelCases.lean (`StepOkAt`), Target/SelFrame.lean (`savedFrame`); doc/measurements.md. 
- **S4.** The owner, against a measurement of at most 0.2% static and 0.4% executed instructions on toy programs: "we're going to have much, much larger programs in the future and generally functions will be much more likely to face register pressure; so I don't think the measurements you're making on toy examples at this scale are really relevant to whether we need the extra registers inside a function." Requirements: a class per location register and clobber sets per event in `Sel.Conv`; the Lin-level check that no location live after an instruction sits in a register it destroys, sound through `Live`/`Flex`; `Sel.Frames` not constraining a suspended activation's caller-saved locations; parallel moves in call and return sequences; both ISAs with `compile_sound`/`compile_sound_arm64` unchanged; the number of caller-saved registers an option; no frame word for a location that is never saved; preserved registers tried first unless a value is not live across a call; synthetic high-pressure functions in the measurements.
- **Consequence of S4.** Built and proved on both targets and on by default: 3 caller-saved locations on x64 (`r8 r9 r10`) and 10 on arm64 (`x4…x7, x10…x14`, `x8`), destroyed by a call and, for `x8`, by an extern call, which loads its system-call number there (`X64.cls`, `A64Reg.cls`); arguments for a callee's caller-saved locations by a parallel move (Target/CallArgs.lean, `Sel.PMove.seq`); with them a function returns at most 5 words on x64 and 4 on arm64; the allocator tries preserved registers first (measured better on the high-pressure functions, doc/measurements.md). Argument registers are locations already, because the internal convention passes arguments in the callee's locations. Not locations: the scratch registers every block needs (x64 `rax rcx`, arm64 `x15…x17`, `x9` the move temporary), the system-call and division registers (x64 `rdx rsi rdi` and `r11`, which `syscall` destroys and qemu does not, so the differential suite could not test it; arm64 `x0…x2`), the result registers (x64 `rax rcx rdx rsi rdi`, arm64 `x0…x3`), `x18`, `x29`, `x30` and the stack pointers. Freeing the system-call, division and result registers needs clobber sets in `Sel.Ops.ExtLaws` and a parallel move for results; a caller-saved location has no frame word (`Sel.frameW`: slot `x` is word `x - c`), and the linked stack bound is `P.stackBytes (frameModel.words k c)`, no larger than before S4 on every measured program (doc/measurements.md).
- **Registers with a fixed role at some instructions.** A register that a system call, a result delivery or a division uses is an ordinary caller-saved location elsewhere, and the instruction's clobber set says where it is destroyed. The registers:

  | | locations | reserved, and why |
  |---|---|---|
  | arm64 | preserved `x19…x28` (`k ≤ 10`, default 6); caller-saved `x4…x7`, `x10…x14`, `x8`, `x0`, `x1`, `x2`, `x3` (`c ≤ 14`, default 14) | `x9`, the parallel-move temporary and the remainder's scratch; `x15…x17`, the far-frame base, operands, the callee frame's address and the temporaries of the `ret`, result and system-call moves; `x18`, the platform register; `x29`, `x30`, `sp` |
  | x64 | preserved `rbx r12…r15` (`k ≤ 5`, default 5); caller-saved `r8 r9 rcx rdi rsi rdx` (`c ≤ 6`, default 6), the System V argument registers | `rax r10`, the scratch of every block (operands, division, addresses); `r11`, which `syscall` destroys on hardware and qemu does not, so the differential suite could not show a wrongly live value there, and the temporary of the `ret` and result moves; `rbp`, the frame pointer of the frame-record chain every function keeps; `rsp` |

  An allocated frame is compared with the source frame in words (`RegAlloc.frameOk`, `Sel.frameW`), so caller-saved locations cost no frame; all 14 are the arm64 default and all 6 the x64 default (2026-11-19, doc/measurements.md). The clobber sets: a call destroys every caller-saved location; an extern call `rcx rdi rsi rdx` (x64) and `x8`, `x0…x2` (arm64); a shift `rcx`, a division `rdx` and a remainder `rdi rsi rdx` (x64). Where an operand or result must not sit in one of these registers (an extern call's operands in `rdi rsi rdx` / `x0…x2`, `ret`'s operands and a call's results in `rdi rsi rdx` / `x0…x3`), the allocator avoids it and the selector checks it (`noFix`, `noArg`, `noRes`).
- **Operands and results in the argument and result registers.** The code that loads the result registers at `ret`, the caller's moves of the results into their locations and the argument set-up of a `write` or `read` of a buffer are each one parallel move (`Sel.PMove.seq` over places that are registers or operands, `Sel.Place`; `Sel.Ops.memMv`, arm64 `A64Reg.retLd`, `retR`), so on arm64 nothing is forbidden: an operand may sit in any argument or result register, a result stays in the register it arrives in, and the allocator tries the register of a value's next use or definition first (the `resReg` and `argReg` fields of `Alloc.Classes`), keeping the allocation without these hints when its frame would be longer. The order of `x0…x3` among the caller-saved locations is ascending so that consecutive result locations can be consecutive result registers. A move after a call is counted as at most `n + n/2` instructions for `n` results (`resFuel`), so the cases' counts are bounds (`Sel.StepOkAt`). x64 does the same: `X64.retLd` and `retW` go through `r11`, returned words 2…4 and system-call arguments are hints. Nothing the registers' fixed roles imply is forbidden on either target; a value is only kept out of a register an instruction destroys while it is live across it.

## The list as signed off 

**Decisions taken here that the human may want to reverse**

1. Sequential only; no threads (doc/design/goals.md).
2. Modules entirely in Lean, with monomorphisation and no run-time dispatch (doc/design/modules.md).
3. Typed arenas over one `Slots` primitive; no untyped region yet (doc/design/arenas.md, Slots).
4. Typestate changes only on owned values (doc/design/protocols.md).
5. Position-independent code only; no optimisation beyond a fixed short list
   (doc/design/compiler.md, The shape of the generated code).
6. ABI subset: 8 integer-class parameters, one result, no callbacks (doc/design/world.md).
7. Relocatable objects trust the system linker; only our own `link` is verified (doc/design/targets.md, Object formats and loaders).
8. `bv_decide` allowed for encoding lemmas only (doc/design/trust.md).
9. World models default to the weakest assumption; anything stronger is a ledger entry (doc/design/world.md).
10. Units are dimension tags with scales, erased by the elaborator (Core sees `U64`); no dimension
    algebra and no unit polymorphism at first
    (doc/design/units.md).
11. Protocols that span reactor steps are stated as refinement of a machine, not as typestate;
    typestate is for handle lifecycles (doc/design/protocols.md).
12. Global types assume we own every role (privilege separation); against an uncontrolled peer only
    one-sided conformance is claimed (doc/design/protocols.md, Global types).
13. Parsers of untrusted input are derived from format descriptions; hand-written ones are the
    exception and are listed by `#audit` (doc/design/security.md, Format descriptions).
14. Arithmetic on sizes, indices and budgets uses the plain obligated or the checked forms; wrapping there is audited
    (doc/design/obligations.md).
