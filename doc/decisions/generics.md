# Generic functions, instances and the containers

These notes cover generic functions and structures, how their instances are compiled and linked, and
the container library built on them. `doc/REFERENCE.md` describes the forms under "Generic functions
and structures" and "Containers".

## Generic functions

- A function is generic over the section variables its signature names, `variable {T : Type}` or
  `variable {n : Nat}`. Its body is checked once and its specification proved once for every value
  of them, and a caller cites that specification, which Lean instantiates.
- Core's types are not extended. A generic body names type parameter `k` as a row of unit cells and
  size parameter `k` as a number of at least `2^64`, which no program's sizes reach, and an instance
  replaces them, `Core.Fn.inst`. Every pass and proof over Core sees only instances.
- A type parameter stands for a type that is not linear and is passed by value, so a parameter's
  convention is the same at every instance. A type argument holds no `usize`, reference or slice,
  checked by `Core.Generic.argsFit`, because the Core statements assume every Lean value of `T` is a
  value of `Data.ty T`, `T_admits`, and a Lean `Nat` may be too large for a word. A container
  counted by a word is a type argument, so containers of containers count by words.
- A parameter of a structure or enum that a data field's type names is a type or size parameter, and
  every other parameter is a type index; `Meta.layoutParams` tells them apart from the fields alone.
  `deriving Data` gives one instance taking `Data T` for each type parameter, and `Vec.layout_ty`
  states the Core type as `Core.Ty.inst`, checked by reduction.
- The Core statements of a generic function, `f.coreSpec`, `f.Agrees`, `f.DenoteEq`, `f.SafeGoal`
  and `f.Contract`, hold for every `T` with `Data T` and every `n`, about the instance's Core term,
  assuming `Data.ty T` is not passed by reference, `T_admits`, and `n < 2^32`. One proof covers
  every instance. A caller cites them at the instance's arguments under the instance's symbol, so a
  call of an instance is proved as any other call.
- A generic function may call another generic function at any arguments, its own parameters among
  them, and may have a precondition, which its normal form tests as a concrete one's does. A generic
  function is not `inline`.
- The statements of a generic function's caller are about a Core term that calls the instance under
  its symbol with placeholders, while the compiled instance calls it under the renamed symbol.
  `Core.Fn.meaning_renameCalls` relates the two meanings.

## Declarations and instances

- The declaration of a generic function holds its parameters, signature and bounds, not its body.
  The unit holds the body beside its object, which only a file that links sees, and the link
  compiles each instance there. An edit of a generic body that keeps the declaration rebuilds no
  importer. Publishing the body in the declaration would be a second way for a caller's compile to
  read a body, which DECISIONS 16 allows only for `inline`. This is the one place where the link
  reads a body, listed among the residual risks of `doc/decisions.md`.
- A module's unit lists the instances its functions call, and for each generic function the
  instances its body calls. `Driver.withInstances` starts from the lists without placeholders,
  substitutes each instance's arguments into its owner's records, and repeats until no instance is
  new, at most one round per generic function. It reads no body of another unit to find instances.
- Each instance is compiled once, in its owner's unit, against the owner's declarations, those its
  module was compiled against, and the instances its body calls, with calls renamed by
  `Core.Fn.renameCalls`. So an instance compiles alike whatever the program links. Its symbol is the
  generic function's followed by `$` and a key per argument, so duplicates coincide. Its unit
  follows its owner's, and instances of one owner follow the order of their generic functions, so
  each precedes its callers in link order.
- The bounds of a generic function are linear in each size parameter, the words of each type
  parameter, and their products, computed from the body by the symbolic cost bound with a node's
  cost linear in the words of the widest type. The compile of each instance checks its own cost,
  stack and signature against the declaration at its arguments and refuses it otherwise, so a caller
  relies on checked facts, `Driver.compileInstance_ok`. One comparison per instance is cheaper than
  a theorem that the symbolic bound covers every instance. `doc/decisions/costs.md` says how the
  generic declaration estimates its code.
- An instance's unit lists the C functions its body calls, and its object defines only the instance,
  so the linker refuses a C call that a Millipede symbol would answer.

## Instances under the headline

- `Link.Separate` lists the units of instances beside the modules', and a compile step records the
  declarations of the instances its module calls beside its imports, `CompileStep.known`. An
  instance's declaration states more than its code needs, so `FnBuild` asks only that the code be
  within its symbol's bounds, `Driver.DeclCovers`, and `RealisesWithin.mono_need` and
  `RealisesCore.mono_cost` carry a realisation to larger bounds.
- A module either defines only generic functions or none, and calls instances only at arguments
  without placeholders, `CompileStep.separable`. A mixed module is not covered: a function's
  position among the unit's declarations would differ from its position among the module's
  functions, and a function that calls an instance its own module defines would need that instance's
  unit first. So the containers' modules define only generic functions and their concrete users live
  elsewhere.
- No function calls a generic function directly, `Driver.checkCallSigs` and
  `Driver.checkPublishedCalls` refuse it, and `linkUnits` refuses a generic `init` or `step`.
- The link of a test reads units' objects only in a file that is not a module, so
  `scripts/test-multimodule.sh` runs `Tests/Programs/GenericHeadline.lean`'s check from a file it
  writes, and checks that `codec` exits with 88.

## Views lent to instances

- A caller lends an instance a slice, a writer, a sticky writer or a cursor as it lends one to any
  function, and the instance compiles as a concrete function that takes one, so the headline needs
  nothing new. `matchParams` binds through a slice's elements, a cursor's window matches any window,
  and an array lent to a slice parameter is checked again once the call has bound its parameters.
- A contract reads a writer's bytes and words as numbers and other elements as themselves. A generic
  writer's contract reads its elements as values of `T`, and `written_map` relates the two at an
  instance at bytes. `written_set` and `written_set_after` serve generic writers' loops.
- A loop over a slice's elements has the static limit `sizeMax`, so `codec`'s ledger states `2^62`
  instructions per step. A generic codec's cost is linear in its input only when the length is a
  size parameter, as the LZ4 decoder's is.

## The containers

- `Vec T n`, `Ring T n` and `SortedVec T n` count their elements with a `UInt64`, and each ghost
  field requires `n ≤ sizeMax`, so the count read as a `usize` is the word's value and containers
  nest, as `Vec (Vec UInt8 4) 3`.
- Each container's model is a `List T` named `toList`, every contract speaks of the model alone, and
  the invariant is one ghost field. A container's lemmas are local `grind` lemmas, with a few public
  ones that callers' goals need, each with a pattern on `toList`.
- A function that stores a value takes it as `&T`, because a parameter of type `T` by value is
  refused when `T` is wider than a word.
- The slot of `Ring`'s element `k` is `slot h k n`, `h + k` or `h + k - n`, which needs neither
  division nor a sum past `2n`.
- `SortedVec` holds `Keyed T` entries with the ghost field `Keyed.Sorted`. `Keyed.rank l k`, the
  number of entries with key at most `k`, is where `insert` puts an entry, so equal keys keep their
  insertion order. `upperBound` bisects for a constant 32 rounds, since a loop's bound is fixed
  before it runs, and `bisect_rank` closes from `l.length < 2^32`.
- Iteration over a container is a counted loop with a constant bound that breaks when the container
  is empty. A generator would hide the bound and the break, but its proof rule would still ask for
  the invariant, so generators are not built.
- `Map V n` removes by tombstone. A probe stops at the key, a vacant slot or after `n` slots, which
  every operation's cost bound carries anyway, and a tombstone changes one tag and keeps every probe
  intact, while backward shift would need a proof about every probe the moves cross. A map with many
  removals probes further on average; `Map.clear` resets it. Its invariant `MapWf` is a ghost field
  with its own `Decidable` instance. `probe`'s contract `Probed` carries the one hard fact, that a
  probe stopping without the key shows the map has no entry for it.
- The automation proves `Map.update.atomic` but not `Map.insert.atomic` or `Map.remove.atomic`,
  whose writes rebuild the map through its ghost field, so `mp prove` proves their whole
  postconditions.
- `Links n` keeps its shape `Links.Inv` as a pre- and postcondition rather than a ghost field,
  because the invariant does not hold between the up to four writes of a link or unlink. A code is
  `0` for the sentinel and `j + 1` for slot `j`. The proofs never walk the list: `Links.Wf l L` says
  the arrays link `L` position by position, and `Wf.insert` and `Wf.erase` describe each write.
- That every code is at most `n` is the ghost field `Links.codes`, not part of `Links.Inv`, because
  a call's safety reads a `usize` argument's bound only from the callee's precondition or a ghost
  field, and `Links.clear` must be callable on any root. The generated proofs do not instantiate a
  ghost field's `∀` over an array, so `Links.next_lt` and its siblings give the bounds through
  `grind_pattern`. A generic structure that holds sizes must bound them in a ghost field and publish
  the bounds as patterns, or no caller can pass it. `Lru.Cache`'s `fits` is the same.
- Operations are named `Map.insert`, `Links.pushBack` and so on, because `mp def` names live in
  `Millipede.Lib` and bare names would collide between containers.
