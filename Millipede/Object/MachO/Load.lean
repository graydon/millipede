module

public import Millipede.Object.MachO.Format

@[expose] public section

/-!
# The Mach-O loader model

The loader model describes what arm64 macOS does when it starts an executable: the kernel's
`execve` (`load_machfile` in XNU) maps the segments and checks the code signature, and dyld,
which the kernel starts first, loads `libSystem` and calls the entry point that `LC_MAIN` gives.
It is a trusted specification. It accepts only files of the narrow shape described in
Format.lean, and it is deliberately stricter than macOS: whatever the model accepts, macOS loads
to the same memory, while the model refuses much that macOS accepts, such as symbols, fixups,
initialisers, more than one section per segment, and unsigned or differently signed files.

`MachO.parse c pageBits stackTop bs` reads the file into an `Image`, or returns `none`, by
checking the following:

1. The header is exactly that of an arm64 `MH_EXECUTE` file with the flags
   `MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`. Its `ncmds` commands fill its
   `sizeofcmds` bytes exactly, and each has a size that is a multiple of 8.
2. The commands are `__PAGEZERO` of `c.pageZero` bytes, then `__TEXT`, then zero or more further
   segments, then the GOT's segment when `c.imports` is not empty, then `__LINKEDIT`,
   `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER`, `LC_UUID`,
   `LC_BUILD_VERSION`, `LC_MAIN`, `LC_LOAD_DYLIB` and `LC_CODE_SIGNATURE`, and nothing else. The
   symbol-table, dynamic-linker, build-version and library commands are exactly the constants of
   Format.lean, so there is no symbol or exported name, and the only library is libSystem.
3. Each image segment's command is in canonical form, with one `S_REGULAR` section that has no
   relocations and lies within the segment, its name is the one for its protection, its maximum and initial protections are
   equal, its file offset and file size are whole pages, and its file range lies before
   `__LINKEDIT`. It becomes a segment with the command's address, its file bytes, its memory size
   and its protection. The kernel fills memory past the file bytes with zeros.
4. `__TEXT` starts at file offset 0 and covers the header page, which is mapped but which the
   model leaves out, followed by the code. Its image segment starts one page after `__TEXT`.
5. The GOT's segment is exactly the command `gotCmds` gives for the end of the last segment in
   memory and the page after the last segment's pages in the file, and its pages in the file
   are zero.
6. `__LINKEDIT` starts on a page boundary, is read-only, follows the last segment or the GOT in
   memory, and runs to the end of the file. It starts with the bind opcodes, which must be
   exactly `bindStream` for the GOT's segment number, so that dyld binds slot `k` to import `k`
   and to nothing else, and `LC_DYLD_INFO_ONLY` gives their offset and size. The 16 bytes
   `linkeditPre` follow, then the code signature, which must equal `codeSignature` of every byte
   before it. The kernel checks a page's
   hash only when the page is first touched, so the model, which checks every page, is stricter.
7. The entry point is `__TEXT`'s address plus `LC_MAIN.entryoff`, and the stack size is
   `LC_MAIN.stacksize` less `c.stackReserve`.
8. The image passes `imageOk`, which requires `Image.valid` and the facts of `Config`.

`load` is then `Image.init abi` of the parsed image. It leaves the GOT unmapped, and serves files
without imports.

`loadSys c abi resolve sys start bs` is the fuller model of a process. `resolve lib f` is the
address at which the system has function `f` of library `lib`, or `none` if it has none, in
which case dyld refuses to start the process and so does the model. It maps the GOT read-only
with slot `k` holding, as 8 little-endian bytes, the address of import `k`, which is what dyld
writes there, and the system's segments `sys`, and starts after the start sequence. macOS may
leave the GOT writable, but the program never writes it, so a run that the stricter model
allows is also a run on macOS.

The model assumes that the program is loaded at the addresses in the file. macOS slides a
position-independent executable by a random amount; compiled code addresses everything relative
to the program counter and never observes an address, as for the stack, whose address the model
fixes at `abi.stackTop`. The model also leaves unmapped what the program does not use: the header
page, `__LINKEDIT`, dyld, libSystem and the rest of the process, which only makes it stricter.
-/

namespace Millipede.MachO

open Millipede.Elf (takeNat zeros chunkLen)

/-- An image segment from its segment command, or `none` if it breaks a rule of rule 3. `limit`
is the file offset of `__LINKEDIT`. -/
def loadSeg (P limit : Nat) (bs : List UInt8) (s : SegCmd) : Option Segment :=
  let p := permOf s.initprot
  if s.initprot < 8 ∧ s.maxprot = s.initprot ∧ s.name = segName p ∧ s.flags = 0 ∧
      s.nsects = 1 ∧ sectOk p s.vmaddr s.fileoff s.filesize s.sects = true ∧ s.fileoff % P = 0 ∧ s.filesize % P = 0 ∧
      s.fileoff + s.filesize ≤ limit then
    some { vaddr := UInt64.ofNat s.vmaddr, bytes := (bs.drop s.fileoff).take s.filesize,
           memSize := s.vmsize, perm := p }
  else none

/-- A segment command, which must be in canonical form. -/
def segOf (c : Cmd) : Option SegCmd :=
  if c.cmd = LC_SEGMENT_64 ∧ encodeSeg (decodeSeg c.body) = c.body then some (decodeSeg c.body)
  else none

/-- The image segments of the commands between `__TEXT` and `__LINKEDIT`. -/
def loadSegs (P limit : Nat) (bs : List UInt8) : List Cmd → Option (List Segment)
  | [] => some []
  | c :: cs =>
    match segOf c >>= loadSeg P limit bs, loadSegs P limit bs cs with
    | some sg, some sgs => some (sg :: sgs)
    | _, _ => none

/-- The code segment that `__TEXT` maps after the header page. -/
def textSeg (P limit : Nat) (bs : List UInt8) (t : SegCmd) : Option Segment :=
  if t.fileoff = 0 ∧ P ≤ t.filesize ∧ P ≤ t.vmsize ∧ t.vmaddr + t.vmsize < 2 ^ 64 then
    loadSeg P limit bs { t with vmaddr := t.vmaddr + P, vmsize := t.vmsize - P, fileoff := P,
                                filesize := t.filesize - P }
  else none

/-- Reads the commands after `__TEXT`: the image segments, the GOT's segment if there are
imports, then the ten fixed commands. -/
def parseCmds (c : Config) (P : Nat) (bs : List UInt8) (t : SegCmd) (rest : List Cmd) :
    Option Image :=
  let mids := rest.take (rest.length - 10)
  let k := mids.length - gotN c
  match rest.drop (rest.length - 10) with
  | [le, di, st, ds, dl, uu, bv, mn, lb, cs] =>
    match segOf le with
    | none => none
    | some lk =>
      let L := lk.fileoff
      let g := chunkLen P (gotSize c)
      let G := L - g
      match textSeg P G bs t, loadSegs P G bs (mids.take k) with
      | some s0, some sgs =>
        let segs := s0 :: sgs
        let bind := bindStream c (segs.length + 1)
        let B := bind.length
        let entryoff := natOfBytes (mn.body.take 8)
        let stacksize := natOfBytes (mn.body.drop 8)
        if L % P = 0 ∧ mids.drop k = gotCmds c P (lastEnd segs) G ∧
            (bs.drop G).take g = zeros g ∧
            lk = ⟨nLINKEDIT, lastEnd segs + g, bs.length - L, L, bs.length - L, 1, 1, 0, 0, []⟩ ∧
            di = dyldInfoCmd (bindOff bind L) B ∧ st = symtabCmd (L + B) ∧
            ds = dysymtabCmd ∧ dl = dylinkerCmd ∧ uu.cmd = LC_UUID ∧ uu.body.length = 16 ∧
            bv = buildCmd ∧ mn = mainCmd entryoff stacksize ∧ entryoff < t.vmsize ∧
            lb = dylibCmd ∧ cs = sigCmd (L + B + 16) (bs.length - (L + B + 16)) ∧
            (bs.drop L).take B = bind ∧ (bs.drop (L + B)).take 16 = linkeditPre ∧
            bs.drop (L + B + 16) = codeSignature (bs.take (L + B + 16)) t.filesize then
          some { segments := segs, entry := UInt64.ofNat (t.vmaddr + entryoff),
                 stackSize := stacksize - c.stackReserve }
        else none
      | _, _ => none
  | _ => none

/-- Parses an executable into the image that macOS maps, or returns `none`. -/
def parse (c : Config) (pageBits : Nat) (stackTop : UInt64) (bs : List UInt8) : Option Image :=
  let ncmds := natOfBytes ((bs.drop 16).take 4)
  let sizeofcmds := natOfBytes ((bs.drop 20).take 4)
  if bs.take HDR_SIZE = encodeHdr ncmds sizeofcmds then
    match decodeCmds ncmds ((bs.drop HDR_SIZE).take sizeofcmds) with
    | some (pz :: tx :: rest) =>
      if pz = pageZeroCmd c then
        match segOf tx with
        | some t =>
          match parseCmds c (2 ^ pageBits) bs t rest with
          | some img => if imageOk c pageBits stackTop img then some img else none
          | none => none
        | none => none
      else none
    | _ => none
  else none

/-- The loader model, which gives the machine state in which the process starts, or `none` when
the file is refused. -/
def load (c : Config) {isa : Isa} (abi : Abi isa) (bs : List UInt8) : Option (MState isa.Regs) :=
  (parse c abi.pageBits abi.stackTop bs).map (·.init abi)

/-- The loader model of a process whose entry point holds a start sequence. `start img` checks
that the bytes at the entry of `img` are the platform's start sequence and gives the address
where the sequence branches to, or `none`. dyld calls the entry point, and the process starts at
that address with the registers that the start sequence sets, which are the ABI's entry
registers. -/
def loadStart (c : Config) {isa : Isa} (abi : Abi isa) (start : Image → Option UInt64)
    (bs : List UInt8) : Option (MState isa.Regs) :=
  (parse c abi.pageBits abi.stackTop bs).bind fun img =>
    (start img).map fun e => { img with entry := e }.init abi

/-- The GOT of an image as dyld leaves it: after the last segment, read-only, with the
addresses `addrs` in its slots and zeros to the end of its pages. -/
def gotSeg (c : Config) (P : Nat) (img : Image) (addrs : List UInt64) : Segment where
  vaddr := UInt64.ofNat (lastEnd img.segments)
  bytes := addrs.flatMap fun a => natBytes 8 a.toNat
  memSize := chunkLen P (gotSize c)
  perm := Perm.r_

/-- The loader model of a whole process, as the module documentation describes. `start img`
checks that the bytes at the entry of `img` are the platform's start sequence and gives the
address where the sequence branches to, or `none`. -/
def loadSys (c : Config) {isa : Isa} (abi : Abi isa)
    (resolve : List UInt8 → List UInt8 → Option UInt64) (sys : List Segment)
    (start : Image → Option UInt64) (bs : List UInt8) : Option (MState isa.Regs) :=
  match parse c abi.pageBits abi.stackTop bs with
  | none => none
  | some img =>
    match Image.resolveAll resolve libSystemPath c.imports, start img with
    | some addrs, some e =>
      some ((img.withSystem (gotSeg c (2 ^ abi.pageBits) img addrs :: sys) e).init abi)
    | _, _ => none

end Millipede.MachO
