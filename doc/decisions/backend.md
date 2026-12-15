# The optimiser's passes

These notes record the passes over Lin that `doc/agents/OPT_PLAN.md` plans, with what each costs
and gains. The plan's budgets and rules are in that file.

## Addressing by base, index and scale

- `Backend.fuseIndex`, in `Backend/Pipeline/IndexAddr.lean`, turns a load or store through `t`
  into Lin's `loadIdx` or `storeIdx` of a base, an index and a scale, when the instructions just
  before it are `u := index * 2^scale; t := base + u`, with a scale of 0 to 3, or `t := base + u`.
  It keeps those two instructions, so the code keeps its indices and labels. The pass is proved,
  `fuseIndexFn_runs`: no label comes between the address and the access, so a run reaches the
  access only through them, and the invariant `Inv` holds the words they wrote.
- The pass runs after dead stores, for a target whose `RegConv` has `indexed`. That is x86-64
  alone, whose selector reads `[base + index * 2^scale + disp]` in one instruction and stores
  through `lea` and one store. AArch64 and RISC-V refuse the indexed forms in selection, so their
  laws hold vacuously, and the backend never makes the forms for them. AArch64's
  `[base, index, lsl #k]` takes only the scale of the access width, and is left for later.
- Lowering is unchanged, as option (a) of the brief asked: a pass after it keeps lowering's
  proofs as they are. Emitting the form in lowering, option (b), would have changed
  `Lower.Sim.found_index` and every target's selection at once.
- The dead sum `t` alone would leave its product `u` behind, because the allocation checker asked
  every dropped instruction's reads to be live. The checker now exempts a dead definition that the
  allocation drops, which `AllocCheck.sound` needed no new argument for, and the allocator takes its
  liveness from the code without its dead definitions, one more liveness per function.
- Measured on x86-64 with `scripts/bench.sh`: `crc32` went from 1.28 times gcc -O1 to 1.05, and
  the other functions stayed within noise. The double round of ChaCha20 stays at 407
  instructions, since it indexes no array. `Examples.Basic` went from 220 instructions to 198, and
  `checksum`'s load of `a[i]` from four instructions to one. The objects of BLAKE2s, the AEAD,
  LZ4 and Poly1305 hold 59, 33, 8 and 6 indexed accesses.
- Shorter code lowers declared costs, which `Driver` takes from the length of the selected code:
  `Udp.crc32` now declares 2^30 instead of 2^31, and `Tests/Programs/CostCalls.lean` follows.
