module

public import Millipede.Link.CCompile
public import Millipede.Top.Driver

@[expose] public section

/-!
# Soundness of an object file for the system linker

`mpc --object` compiles a program with C calls to a relocatable ELF object, which the system linker
links with the C code into an executable. Millipede does not model the executable the system
linker writes, so what the system linker and the loader do is an assumption, `SysLink`, stated
over the selected program `A` whose assembly the object file holds: every memory of the running
process holds `A`'s code and data at the addresses that the symbol assignment gives them, with no
page both writable and executable, the data region's symbol is at the address the C functions'
contracts name, and the process starts at the object's entry symbol with a fresh stack of the
object's stack size. Together with C-ABI conformance of the C code, `CAbi`, this gives the
soundness of the program that the object file carries.

## Theorem map

- `objectC_sound` says that the object file that `Compile.objectC` writes holds the assembly of a
  selected program `A`, and that a process which the system linker and the loader start from it as
  `SysLink` says runs as the source, as `CSoundFrom` states. It follows from `objLinkC_sound`.
- `Entry.unitOf_objectC` says that the unit of an entry for x64 Linux, compiled to an object as
  `mpc --object` does, gives the object file of `Compile.objectC` for the entry's program, so
  `objectC_sound` covers it; `Entry.cExts_eq` gives the entry's C functions as its program's.
-/

namespace Millipede.Comp.X64

/-- What the system linker and the loader do with an object file that holds the assembly of the
selected program `A`, with entry symbol `entry` and stack size `stack`, when they start a process in
the machine state `s₀`. This is proof-only evidence and a trusted assumption, because Millipede does
not model the executable that the system linker writes. The symbol assignment `symTab` is where the
system linker placed each of `A`'s symbols and each C function, and `Ctx` holds of every memory the
process can reach. -/
structure SysLink (A : Asm.Prog Millipede.X64.arch) (entry : String) (stack : Nat)
    (symTab : String → Option UInt64) (Ctx : Memory → Prop) (D : UInt64)
    (s₀ : MState Millipede.X64.Regs) : Prop where
  /-- the data region's symbol, when the linker places it, is at `D` -/
  region : ∀ a, symTab Sel.memSym = some a → a = D
  /-- the stores of the process keep the memories `Ctx` describes -/
  stable : Stable Ctx
  /-- every memory of `Ctx` holds `A`'s code and data, relocated to the addresses of `symTab`, and
  has no page both writable and executable -/
  loaded : ∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX
  /-- the starting memory is one of `Ctx` -/
  init : Ctx s₀.mem
  /-- the process starts at `entry` with a zeroed stack of `stack` bytes and the world's start -/
  start : Start ⟨A, [], []⟩ symTab entry stack s₀

/-- The object file that `Compile.objectC` writes for a safe program `p` whose C functions all
declare a cost and a stack holds the assembly of a selected program `A`, which runs as `p`. There
are a Lin program `P'` and `A` such that the file's bytes are the ELF form of `A`'s assembly, and
every process that the system linker and the loader start from the file as `SysLink` says, with C
code that conforms to the C ABI as `CAbi` states for the C functions `cFns p.cExts P'`, runs as `p`,
as `CSoundFrom` states. The proof is `objLinkC_sound`, because `objectC` writes the object of
`objLinkC` with its entry symbol and stack size. -/
theorem objectC_sound {p : Program} {o : Compile.Options} {obj : Compile.SysObject}
    (h : Compile.objectC p o = .ok obj) (hs : p.Safe) (hd : cDeclared p.cExts = true) :
    ∃ (P' : Lin.Prog) (A : Asm.Prog Millipede.X64.arch) (asmObj : Obj),
      (Compile.x64BackendC o p.cExts).assemble A = .ok asmObj ∧
      ElfRel.writeByteArray ElfRel.x64 asmObj = .ok obj.bytes ∧
      ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (D : UInt64)
        (s₀ : MState Millipede.X64.Regs),
        SysLink A obj.entry obj.stack symTab Ctx D s₀ →
        CAbi symTab Ctx D P'.mem (cFns p.cExts P') → CSoundFrom p P' s₀ := by
  -- `objectC` is `objLinkC` followed by the ELF writer, which keeps the entry and the stack size
  unfold Compile.objectC Compile.SysObject.ofLink at h
  cases hr : Compile.objLinkC p o with
  | error e => rw [hr] at h; cases h
  | ok r =>
  rw [hr] at h
  cases hw : ElfRel.writeByteArray ElfRel.x64 r.1 with
  | error e => simp [hw, bind, Except.bind] at h
  | ok bytes =>
  simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨P', A, hA, -, hs'⟩ := objLinkC_sound hr hs hd
  exact ⟨P', A, r.1, hA, hw, fun symTab Ctx D s₀ L habi =>
    hs' symTab Ctx D L.region L.stable L.loaded habi s₀ L.init L.start⟩

end Millipede.Comp.X64

namespace Millipede

/-- The C functions of an entry are those of its program, also when the entry carries a library,
because the library's table is coherent with the program it closes to. -/
theorem Entry.cExts_eq (e : Entry) : e.cExts = e.prog.cExts := by
  unfold Entry.cExts
  split
  · rename_i l _
    have hc := l.coh
    rw [l.closed] at hc
    exact Program.cExtsT_eq hc
  · rfl

/-- The unit of an entry for x64 Linux, compiled to an object for the system linker as
`mpc --object` does, gives the object file of `Compile.objectC` for the entry's program, when the
entry's program is proved safe for 64-bit sizes, so `Comp.X64.objectC_sound` covers that file. -/
theorem Entry.unitOf_objectC (e : Entry) (o : Compile.Options) (hw : x64Linux.wordBits ∈ e.widths) :
    (e.unitOf o [x64Linux]).force.objectC id o = Compile.objectC e.prog o := by
  simp only [UnitOf.objectC, UnitOf.force, Entry.unitOf, hw, not_true_eq_false, ite_false,
    UnitOf.sec?, UnitOf.codeFor, List.map_cons, List.map_nil, List.find?_cons, beq_self_eq_true,
    Bool.and_self, ite_true, Entry.front_eq, Entry.cExts_eq, Compile.objectC, Compile.objLinkC,
    Compile.objLinkCands, Compile.Code.force, List.foldl_map]
  rfl

end Millipede
