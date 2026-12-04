module

public import Millipede.Top.Compile
public import Millipede.Object.ElfRel.Write
public import Millipede.Compile.CCheck

@[expose] public section

/-!
# Relocatable objects of a program

`Compile.objects p t` compiles program `p` for target `t` up to the assembler and writes the
object as an ELF relocatable file, which a system linker can link with other objects. The result
is a list of named files, which holds the one object of the program, `prog.o`, into which the
compiler assembles every function and data item. `Compile.objLink` gives that `Obj` with the
settings Millipede's own linker uses for it, whose entry symbol a system linker must also be
given.

The object is that of the program `compileWith o` compiles: `compileRun` chooses the
configuration of Core passes, falling back to fewer passes when the pipeline refuses the
optimised program, and the object is assembled from the program that configuration gives.
`objLink_compileRun` proves that linking the object with `link` and writing the result in the
target's executable format gives exactly the bytes of the executable that `compileWith o`
returns. Nothing is proved about what a system linker makes of the object.
-/

namespace Millipede.Compile

/-- The pipeline of backend `B` up to instruction selection and the budget check, with the
linker settings for the selected program. -/
def selOf (B : Backend) (p : Program) : Except String (Asm.Prog B.arch × Link.Config) := do
  if checks p = false then
    throw "compile: a term the borrow checker rejects, or a lens, constructor or split without a certificate of its law"
  let fp ← Flat.lower p
  let P ← B.prep (Lin.linearizeTab (Flat.hoist fp) p.mainData)
  let A ← B.select P
  if B.budgetOk P = false then throw B.budgetMsg
  pure (A, B.linkConfig P)

/-- The pipeline of backend `B` up to the assembler, with the linker settings for its object. -/
def objOf (B : Backend) (p : Program) : Except String (Obj × Link.Config) := do
  let (A, cfg) ← selOf B p
  let obj ← B.assemble A
  pure (obj, cfg)

/-- The executable pipeline is the object pipeline followed by `link` and the format's writer. -/
theorem objOf_link (B : Backend) (p : Program) (obj : Obj) (cfg : Link.Config)
    (h : objOf B p = .ok (obj, cfg)) :
    bytesOf B p = (Link.link cfg [obj]).bind B.target.fmt.write := by
  unfold objOf selOf at h
  unfold bytesOf lowerAt backOf backendOf
  cases hc : checks p <;> cases hl : Flat.lower p <;>
    simp only [hc, hl, ite_true, ite_false, bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq, pure, Except.pure] at h ⊢
  rename_i fp
  cases hq : B.prep (Lin.linearizeTab (Flat.hoist fp) p.mainData) <;> simp only [hq, reduceCtorEq] at h ⊢
  rename_i Q
  cases hs : B.select Q <;> simp only [hs, reduceCtorEq] at h ⊢
  cases hb : B.budgetOk Q <;>
    simp only [hb, ite_true, ite_false, reduceCtorEq] at h ⊢
  rename_i A
  cases ha : B.assemble A <;> simp only [ha, reduceCtorEq] at h ⊢
  cases h
  rfl

/-- The object of `p` for target `t` with options `o` and its linker settings, assembled from
the program that `compileRun o p t` compiles. -/
def objLink (p : Program) (t : Target) (o : Options := {}) : Except String (Obj × Link.Config) :=
  match Backend.of? t o with
  | none => .error ("compile: unsupported target " ++ t.name)
  | some B => do
    let (_, c) ← compileRun o p t
    objOf B (c.optimize t.costModel t.frameModel p)

/-- Linking the object of `objLink` with Millipede's linker and writing the image gives the
executable that `compileWith` returns. -/
theorem objLink_compileRun {o : Options} {p : Program} {t : Target} {B : Backend}
    {obj : Obj} {cfg : Link.Config} {bs : ByteArray} {c : Opt.Config}
    (hB : Backend.of? t o = some B) (hc : compileRun o p t = .ok (bs, c))
    (h : objLink p t o = .ok (obj, cfg)) :
    (Link.link cfg [obj]).bind B.target.fmt.write = .ok bs.data.toList := by
  unfold objLink at h
  rw [hB, hc] at h
  rw [← objOf_link B _ obj cfg h, compileRun_bytesOf hB hc]

/-- The ELF machine of a target, or `none` for a target without relocatable objects. -/
def relMach (t : Target) : Option ElfRel.Mach :=
  if t.name = x64Linux.name then some ElfRel.x64
  else none

/-- The relocatable object file of `p` for target `t`, which is the one object of `objLink`, named
`prog.o`. -/
def objects (p : Program) (t : Target) (o : Options := {}) :
    Except String (List (String × ByteArray)) := do
  let (obj, _) ← objLink p t o
  match relMach t with
  | none => throw ("elfrel: no relocatable format for " ++ t.name)
  | some m => pure [("prog.o", ← ElfRel.writeByteArray m obj)]

/-! ## Programs that call C functions

A program that calls a C function compiles only to an object, because Millipede's linker resolves
no symbol outside the program. `objectC` selects on the platform that accepts calls of C functions
and writes the object, whose undefined symbols are the C functions, and returns it with the symbol
of its entry function and the stack bound of its Lin program. The system linker links the object
with the C code, and nothing is proved of what it makes. -/

/-- The x64 platform that accepts calls of C functions in the programs that pass `align`, and
refuses a C call elsewhere with the message `alignErr`. -/
def cPlatOf (align : Lin.Prog → Bool) (alignErr : String) : X64.Plat :=
  { cCalls := true, align, alignErr }

/-- The x64 platform that accepts calls of C functions in a whole program that passes
`X64.alignOk`. -/
def cPlat : X64.Plat := cPlatOf X64.alignOk X64.alignMsg

/-- The x64 backend with options `o` on the platform `cPlat`, for a program whose C functions are
declared by `exts`. Before it selects, it checks the program's C calls against `exts`. -/
def x64BackendC (o : Options) (exts : List (String × CExt)) : Backend :=
  { x64Backend o with
    select := fun P => guarded (x64AbiOk o P)
      (guarded (Comp.X64.cCallsOk exts P) (X64.select (x64K o) (x64C o) P o.sel cPlat))
    budgetOk := fun P => X64.budgetAt (x64K o, x64C o) X64.costModel P o.sel cPlat }

/-- The backend of `B` on a lowered program up to the assembler, with its linker settings. -/
def objOfLowered (B : Backend) (l : Lowered) : Except String (Obj × Link.Config) := do
  let P ← B.prep (Lin.linearizeTab l.tab l.mainData)
  let A ← B.select P
  if B.budgetOk P = false then throw B.budgetMsg
  let obj ← B.assemble A
  pure (obj, B.linkConfig P)

/-- An object for the system linker, which is data: the bytes of the relocatable file, the symbol
where execution starts and the program's stack bound in bytes. -/
structure SysObject where
  bytes : ByteArray
  entry : String
  stack : Nat

/-- The object and linker settings of the first of the candidates `cands` that the backend with
options `o` on `cPlat` accepts, where `get` gives a candidate's lowered program and `exts` declares
the program's C functions. -/
def objLinkCands {β : Type} (get : β → Except String Lowered) (o : Options)
    (exts : List (String × CExt)) (cands : List (Opt.Config × β)) : Except String (Obj × Link.Config) :=
  cands.foldl (fun acc cand => match acc with
    | .ok r => .ok r
    | .error _ => (get cand.2).bind (objOfLowered (x64BackendC o exts)))
    (.error "compile: no program to compile")

/-- The object of `p` for x64 Linux with options `o` and its linker settings, from the first of
the frontend's candidates that the backend on `cPlat` accepts, as `compileRun` chooses its
candidate. -/
def objLinkC (p : Program) (o : Options := {}) : Except String (Obj × Link.Config) :=
  objLinkCands Thunk.get o p.cExts (front o p x64Linux).cands

/-- The object file for the system linker of an object with its linker settings. -/
def SysObject.ofLink (r : Obj × Link.Config) : Except String SysObject := do
  let bytes ← ElfRel.writeByteArray ElfRel.x64 r.1
  pure ⟨bytes, r.2.entry, r.2.stackSize⟩

/-- The object file of `p` for x64 Linux with options `o`, for the system linker. -/
def objectC (p : Program) (o : Options := {}) : Except String SysObject :=
  (objLinkC p o).bind SysObject.ofLink

end Millipede.Compile
