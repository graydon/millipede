module

public import Millipede.Top.Compile
public import Millipede.Object.ElfRel.Write

@[expose] public section

/-!
# Relocatable objects of a program

`Compile.objects p t` compiles program `p` for target `t` up to the assembler and writes the
object as an ELF relocatable file, which a system linker can link with other objects. The result
is a list of named files, which holds the one object of the program, `prog.o`, into which the
compiler assembles every function and data item. `Compile.objLink` gives that `Obj` with the
settings Millipede's own linker uses for it, whose entry symbol a system linker must also be
given.

`Compile.objects p t o (some (n, grp))` instead splits the functions over `n` objects, function
`i` into object `grp i`, and writes `prog.0.o` to `prog.<n-1>.o`, which `Compile.splitLink`
gives as `Obj`s. The objects of a split call one another with the compiler's internal calling
convention, which is not an interface between separately compiled code, so a split only serves to
test linkers, and no driver offers it.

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
  let P := B.prep (Lin.linearizeTab (Flat.hoist fp) p.memBytes)
  let A ← B.select P
  if B.budgetOk P = false then throw B.budgetMsg
  pure (A, B.linkConfig P)

/-- The pipeline of backend `B` up to the assembler, with the linker settings for its object. -/
def objOf (B : Backend) (p : Program) : Except String (Obj × Link.Config) := do
  let (A, cfg) ← selOf B p
  let obj ← B.assemble A
  pure (obj, cfg)

/-- The pipeline of backend `B` up to the assembler, with the selected program's functions split
over `n` objects, function `i` into object `grp i`, and the linker settings. -/
def splitOf (B : Backend) (p : Program) (n : Nat) (grp : Nat → Nat) :
    Except String (List Obj × Link.Config) := do
  let (A, cfg) ← selOf B p
  let objs ← Asm.assembleSplit B.asm A n grp
  pure (objs, cfg)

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
  cases hs : B.select (B.prep (Lin.linearizeTab (Flat.hoist fp) p.memBytes)) <;> simp only [hs, reduceCtorEq] at h ⊢
  cases hb : B.budgetOk (B.prep (Lin.linearizeTab (Flat.hoist fp) p.memBytes)) <;>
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
    objOf B (c.optimize t.κ t.φ p)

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
  else if t.name = arm64Linux.name then some ElfRel.a64
  else none

/-- The objects of `p` for target `t` with options `o`, with the functions split over `n` objects
by `grp`, and their linker settings, assembled from the program that `compileRun o p t`
compiles. -/
def splitLink (p : Program) (t : Target) (o : Options := {}) (n : Nat) (grp : Nat → Nat) :
    Except String (List Obj × Link.Config) :=
  match Backend.of? t o with
  | none => .error ("compile: unsupported target " ++ t.name)
  | some B => do
    let (_, c) ← compileRun o p t
    splitOf B (c.optimize t.κ t.φ p) n grp

/-- Writes each object as a relocatable file, named `prog.o` when there is one and
`prog.<k>.o` for object `k` of a split. -/
def writeObjects (m : ElfRel.Mach) (split : Bool) : Nat → List Obj →
    Except String (List (String × ByteArray))
  | _, [] => .ok []
  | k, o :: os => do
    let b ← ElfRel.writeByteArray m o
    let rest ← writeObjects m split (k + 1) os
    pure ((if split then s!"prog.{k}.o" else "prog.o", b) :: rest)

/-- The relocatable object files of `p` for target `t`, which are the one object of the program,
or with `split := some (n, grp)` the `n` objects of `splitLink`. -/
def objects (p : Program) (t : Target) (o : Options := {})
    (split : Option (Nat × (Nat → Nat)) := none) :
    Except String (List (String × ByteArray)) := do
  let objs ← match split with
    | none => (objLink p t o).map fun (obj, _) => [obj]
    | some (n, grp) => (splitLink p t o n grp).map (·.1)
  match relMach t with
  | none => throw ("elfrel: no relocatable format for " ++ t.name)
  | some m => writeObjects m split.isSome 0 objs

end Millipede.Compile
