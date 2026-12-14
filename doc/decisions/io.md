# Input and output

These notes cover byte slices through externs and system calls, files and sockets, and the buffered
I/O library. `doc/REFERENCE.md` describes externs under "Effects".

- An extern passes a byte slice as the word of its address and the word of its length, and Core
  passes it as its length word and its bytes. `mp extern` accepts scalars and byte slices. Its
  triple states the event exactly: a system call reads the bytes of its shared slices and a C
  function those of all its slices, and an exclusive slice afterwards holds `Core.layBytes old out`,
  the answer's bytes from its front and its old bytes past them. Any run of bytes is an array of
  bytes, so the call is never stuck on what the answer writes. `Core/ExternBytes.lean` evaluates the
  call by `simp` without unfolding an array's layout.
- `read`, `write` and the other bulk externs state no contract. A contract is an assumption the
  ledger lists, and the triple already says which bytes travel. That a count is at most the slice's
  length is a comparison the program makes at run time anyway, because Linux answers an error as its
  negated number. A count is a `usize`, which a contract's result may not be.
- `SyscallSpec.linux` models `read`, `write`, `close`, `socket`, `connect`, `sendto`, `bind`, `exit`
  and `exit_group`. `linuxBufferSlots` gives each its argument words, which argument is each
  buffer's address with the length next, and whether the call writes it. `SyscallSpec.linuxAgrees`
  refuses a signature whose slices are not those slots and a slice passed to any other system call.
- `openat` and `recvfrom` are C functions, `mp_open` and `mp_recvfrom` of `scripts/examples/sys.c`,
  because `openat` reads a zero-terminated path and `recvfrom` writes the sender's address length
  through a pointer, so neither passes a buffer as an address and a length. `mp_open` copies a path
  of at most 255 bytes.
- A program reads its command line from `/proc/self/cmdline`, which needs no change to the process's
  start, the loader model or the reactor's semantics, since the arguments arrive as a `read`'s
  answer. It is Linux only, and `Lib/Args.lean` reads the first 4096 bytes.
- `Lib/Io.lean` keeps each buffer as an array beside its state, because a slice is taken only of an
  array variable or a reference parameter and an effectful function may not take an exclusive slice.
  Its counts are words, because a structure with a `usize` field has no `Data.Fits`.
- `scripts/examples/bufio.c` buffers 64 KiB of input and output so that an extern call per byte is
  not a system call per byte, and `mp_flush` writes the output before each exit.
- A loop of `writeAll` states its offset in an `invariant` clause. A slice of a type that fits is
  admitted whatever computed it, `Effect.admitsPassed_slice`, and `grind` is given
  `Effect.pow_bits_ge` and `toNat_le_u64`.
- In `sums`, a program of ten modules, the link takes about two seconds, and an edit of the body of
  `fnvUpdate` rebuilds `SumFnv` alone, in about five seconds.
- The ledger of every program says `system calls: none`, because `Build.ledger` leaves the list
  empty and no caller fills it. Filling it needs each unit to record its system calls, as `cImports`
  records C functions.
