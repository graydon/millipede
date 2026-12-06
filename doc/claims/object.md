# Open claims of the object writer, linker and loader

- `Millipede.Reader.readRelocatable_relocatableBytes.Statement`: reading the ELF bytes `Elf.relocatableBytes` gives for a well-formed object gives the object back with its local symbols first, every import global and its relocations grouped by section. Blocked by read-back lemmas for the little-endian fields, the string tables and the placement of sections in the file; `Millipede/Tests/Object.lean` checks it on the sample objects.
