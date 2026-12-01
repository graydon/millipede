module

public import Millipede.Top.LedgerTab
public import Millipede.Compile.UnitFile
public import Millipede.Object.ElfRel.Objects

@[expose] public section

/-!
# The driver's entries

`compile_sound` takes `p.Safe` as a premise, so the image of a program whose obligations are not
proved carries no guarantee. The driver therefore compiles only an `Entry`, which cannot be built
without that proof, and the ledger it writes names the theorem. `#mp_compile p "out"` builds the
entry of any program whose `p.safe` is proved and writes the image and the ledger, and it refuses
a program without `p.safe` and names what is missing.

The frontend makes the compilation unit of an entry, which holds its name, description and safety
theorem with the lowered programs, and `Entry.writeUnit` writes it to a file. The backend compiles
a unit and writes the same image and ledger as `#mp_compile`, whether the unit comes from a file,
as in `lake exe mpc`, or from the frontend in the same process. `Entry.unitOf_compile` proves that
the backend on an entry's unit gives the bytes of `compileRun`.
-/

namespace Millipede

/-- A program that the driver may compile, with the proof of `prog.Safe` that `compile_sound`
needs as its premise, on a target whose largest size `Word.max` is `2^b - 1` for one of the
entry's widths `b`. -/
structure Entry where
  /-- the name of the image, used by the ledger and by `mpc NAME` for a unit of the registry -/
  name : String
  /-- one line for the ledger -/
  desc : String
  prog : Program
  /-- the widths of a size in bits of the targets that `safe` covers, 32 and 64 for a program
  proved safe without knowing the target's largest size -/
  widths : List Nat
  /-- every obligation of every step holds, for every oracle, on a target of one of `widths` -/
  safe : ∀ b ∈ widths, Word.max = 2 ^ b - 1 → prog.Safe
  /-- the name of the theorem that `safe` cites, which the ledger shows -/
  safeThm : String
  /-- the chain of `requires` from the program's `init` or `step` to the function that needs a
  wider size, empty when `widths` holds both widths -/
  narrow : String
  /-- the program over the library of its named functions, with which the frontend lowers each
  of them once; without it, a callee is lowered at each of its call sites and the copies are
  hoisted -/
  lib : Option (Compile.Lib prog) := none
  /-- the callees that the Core inliner leaves called: the functions that a function of another
  module calls and that are not declared `inline` -/
  noInline : List String := []

/-- The widths of a program proved safe for every target, which `Word.max_cases` covers. -/
def Entry.allWidths : List Nat := [32, 64]

/-- A program proved safe without knowing `Word.max` is safe at both widths. -/
theorem Entry.safe_all {p : Program} (h : p.Safe) : ∀ b ∈ Entry.allWidths, Word.max = 2 ^ b - 1 →
    p.Safe := fun _ _ _ => h

/-- A program proved safe for the targets of one width `b` is safe at the widths `[b]`. -/
theorem Entry.safe_one {p : Program} {b : Nat} (h : Word.max = 2 ^ b - 1 → p.Safe) :
    ∀ c ∈ [b], Word.max = 2 ^ c - 1 → p.Safe := by
  intro c hc; rw [List.mem_singleton.mp hc]; exact h

/-- A program whose `init` is safe and whose `step` is safe from every root and world is `Safe`.
This serves programs without an invariant, such as `Examples.sum`. -/
theorem Program.safe_of_parts (p : Program) (hi : ∀ oracle, p.init.safe oracle .nil .nil World.init)
    (hs : ∀ oracle r w, p.step.safe oracle .nil (.cons r .nil) w) : p.Safe :=
  fun oracle => ⟨hi oracle, fun _ => hs oracle _ _⟩

/-- The optimisation switches of a driver run, read from the environment variable `MP_OPT`, which
is `all`, `none`, `name,…` or `-name,…`. When it is absent every pass is on, and an unknown pass
name is an error. -/
def Opt.Config.fromEnv : IO Opt.Config := do
  match ← IO.getEnv "MP_OPT" with
  | .none => return Opt.Config.all
  | .some s => match Opt.Config.parse s with
    | .ok o => return o
    | .error e => throw (IO.userError e)

/-- The frontend on the entry's program, over its library when it has one. -/
def Entry.front (e : Entry) (o : Compile.Options) (t : Target) :
    Compile.Code (Thunk (Except String Compile.Lowered)) :=
  match e.lib with
  | some l => Compile.frontL o t l
  | none => Compile.front o e.prog t

theorem Entry.front_eq (e : Entry) (o : Compile.Options) (t : Target) :
    e.front o t = Compile.front o e.prog t := by
  unfold Entry.front; split
  · exact Compile.frontL_eq o t _
  · rfl

/-- The static memory of the entry's program, computed with its library's table when it has
one. -/
def Entry.memBytes (e : Entry) : Nat :=
  match e.lib with
  | some l => Flat.memBytesT l.T e.prog
  | none => e.prog.memBytes

/-- The ledger's facts of the entry's program for target `t`, computed with its library's table
when it has one. -/
def Entry.facts (e : Entry) (t : Target) : Ledger.Facts :=
  match e.lib with
  | some l => Ledger.Facts.ofT l.T e.prog t
  | none => Ledger.Facts.of e.prog t

/-- The extern symbols of the entry's program, computed with its library's table when it has
one. -/
def Entry.externs (e : Entry) : List String :=
  match e.lib with
  | some l => e.prog.externsT l.T
  | none => e.prog.externs

/-- The C functions of the entry's program, computed with its library's table when it has one. -/
def Entry.cExts (e : Entry) : List (String × CExt) :=
  match e.lib with
  | some l => e.prog.cExtsT l.T
  | none => e.prog.cExts

/-- The unit of entry `e` for the targets `ts`, made by the frontend under options `o`. Each
section's code is `Compile.front o e.prog t`, run over the entry's library when it has one,
whose candidates are lowered when first used, and its stack bound and reactor-step costs are those
of the source under the target's models. -/
def Entry.unitOf (e : Entry) (o : Compile.Options) (ts : List Target) :
    UnitOf (Thunk (Except String Compile.Lowered)) where
  name := e.name
  desc := e.desc
  safeThm := e.safeThm
  widths := e.widths
  narrow := e.narrow
  externs := e.externs
  cExts := e.cExts
  memBytes := e.memBytes
  opt := o.opt
  secs := ts.map fun t =>
    let f := e.facts t
    { target := t.name, stack := f.stack, cost0 := f.cost0, cost1 := f.cost1,
      code := e.front o t }

/-- The candidates of section `s` of `u` that the backend tries under options `o`. They are all of
the section's when `o` asks for the passes the unit was made with, and otherwise those from the
candidate whose configuration is `o.opt` on, so that a unit made with every pass and the fallback
also serves `o.opt` with every pass off. -/
def UnitOf.codeFor {β : Type} (u : UnitOf β) (s : UnitSec β) (o : Compile.Options) :
    Compile.Code β :=
  if o.opt.on == u.opt.on && o.opt.rounds == u.opt.rounds then s.code
  else ⟨s.code.cands.dropWhile fun x => !(x.1.on == o.opt.on && x.1.rounds == o.opt.rounds),
    s.code.wrap⟩

/-- The refusal of a unit whose program is not proved safe at the width of target `t`, naming
the chain of `requires` that narrows it. -/
def UnitOf.widthMsg {β : Type} (u : UnitOf β) (t : Target) : String :=
  s!"compile: the unit {u.name} is proved safe only for {" and ".intercalate (u.widths.map
    (s!"{·}-bit"))} sizes, and the target {t.name} has {t.wordBits}-bit sizes" ++
    (if u.narrow.isEmpty then "" else s!": {u.narrow}")

/-- The backend on unit `u` for target `t` under options `o`, which returns the image and the
configuration of Core passes of the candidate it compiled. It refuses a target whose width of a
size is not one of the unit's widths, a target the unit has no section for and passes the unit
has no candidate for. -/
def UnitOf.compile {β : Type} (get : β → Except String Compile.Lowered) (o : Compile.Options)
    (t : Target) (u : UnitOf β) : Except String (ByteArray × Opt.Config) :=
  if t.wordBits ∉ u.widths then .error (u.widthMsg t) else
  match u.sec? t.name with
  | none => .error s!"compile: the unit {u.name} holds no program for the target {t.name}"
  | some s =>
    let c := u.codeFor s o
    if c.cands.isEmpty then
      .error s!"compile: the unit {u.name} holds no program optimised by {o.opt.describe}"
    else Compile.back o t get c

/-- The unit of an entry for one target, compiled by the backend, gives the bytes of `compileRun`,
so a unit file made by the frontend and compiled by the backend gives the bytes of `compile`,
for a target of one of the entry's widths. -/
theorem Entry.unitOf_compile (e : Entry) (o : Compile.Options) (t : Target)
    (hw : t.wordBits ∈ e.widths) :
    (e.unitOf o [t]).force.compile id o t = compileRun o e.prog t := by
  have hne : (Compile.front o e.prog t).cands.isEmpty = false := by
    unfold Compile.front; split <;> rfl
  simp only [Entry.front_eq, UnitOf.compile, UnitOf.force, Entry.unitOf, hw, not_true_eq_false,
    ite_false, UnitOf.sec?, UnitOf.codeFor,
    List.map_cons, List.map_nil, List.find?_cons, beq_self_eq_true,
    Bool.and_self, ite_true]
  simp only [Compile.Code.force, List.isEmpty_map, hne, Bool.false_eq_true, ite_false]
  exact Compile.back_force o t id _

/-- The unit of an entry with a library compiles to the bytes of `compileRun` on the library
program's closed program, so `compileWith_sound_lib` covers the image with the trace of the
library program. -/
theorem Entry.unitOf_compile_lib (e : Entry) (l : Compile.Lib e.prog) (o : Compile.Options)
    (t : Target) (hw : t.wordBits ∈ e.widths) :
    (e.unitOf o [t]).force.compile id o t = compileRun o l.lp.closed t := by
  rw [Entry.unitOf_compile e o t hw, l.closed]

/-- The facts of section `s` of `u` that the ledger prints. -/
def UnitOf.facts {β : Type} (u : UnitOf β) (s : UnitSec β) : Ledger.Facts :=
  ⟨u.externs, u.memBytes, s.stack, s.cost0, s.cost1, u.cExts⟩

/-- Compiles unit `u` for `t` with options `o`, which by default run every Core pass and register
allocation. It writes the executable file to `out` and the assumption ledger for `t` to
`out.ledger.txt`, naming the unit's safety theorem, the passes that ran, and whether the backend
fell back to a shorter prefix of them. It returns the image's size, or the refusal. -/
def UnitOf.emit {β : Type} (get : β → Except String Compile.Lowered) (u : UnitOf β) (out : String)
    (t : Target := x64Linux) (o : Compile.Options := {}) : IO (Except String Nat) := do
  match u.compile get o t, u.sec? t.name with
  | .error err, _ => return .error err
  | .ok _, none => return .error s!"compile: the unit {u.name} holds no program for the target {t.name}"
  | .ok (b, c), some s =>
    let opt := if c.on == o.opt.on || o.opt.passes.isEmpty then c.describe
      else s!"{c.describe}: FALLBACK (the program optimised by {o.opt.describe} was refused)"
    IO.FS.writeBinFile out b
    IO.setAccessRights out
      { user := { read := true, write := true, execution := true },
        group := { read := true, execution := true },
        other := { read := true, execution := true } }
    -- A theorem for one width is cited at the target's largest size.
    let thm := if u.widths.length < 2 then s!"{u.safeThm} (Word.max = 2^{t.wordBits} - 1)"
      else u.safeThm
    IO.FS.writeFile (out ++ ".ledger.txt") (ledgerOf u.name u.desc (u.facts s) b.size thm t o opt
      (imageStack t b))
    return .ok b.size

/-- The object file for the system linker of unit `u` for x64 Linux under options `o`, from the
first candidate that the backend on the platform accepting calls of C functions accepts. It refuses
a unit not proved safe for 64-bit sizes and a unit without an x64 Linux section. -/
def UnitOf.objectC {β : Type} (get : β → Except String Compile.Lowered) (o : Compile.Options)
    (u : UnitOf β) : Except String Compile.SysObject :=
  if x64Linux.wordBits ∉ u.widths then .error (u.widthMsg x64Linux) else
  match u.sec? x64Linux.name with
  | none => .error s!"compile: the unit {u.name} holds no program for the target {x64Linux.name}"
  | some s => (Compile.objLinkCands get o u.cExts (u.codeFor s o).cands).bind Compile.SysObject.ofLink

/-- How the program of a unit with C functions `cs` and Lin stack bound `stack` bounds its stack
when it runs from a system linker's executable: by `stack` bytes when every C function declares
its stack, and otherwise by the system linker's default stack, naming the C functions without a
declared stack. -/
def objStackText (cs : List (String × CExt)) (stack : Nat) : String :=
  match cs.filter (·.2.stack.isNone) with
  | [] => s!"at most {stack} bytes"
  | undeclared => s!"no bound: the object relies on the system linker's default stack, because " ++
    s!"{", ".intercalate (undeclared.map (·.1))} declare{if undeclared.length == 1 then "s" else ""} no stack"

/-- The ledger of the object of unit `u` with the facts `f`, whose file has `size` bytes, entry
symbol `entry` and Lin stack bound `stack`, compiled with options `o`. No theorem covers the
object, because the system linker links it with the C code, and the ledger lists what the program
assumes about its C functions. -/
def objLedger (name desc : String) (f : Ledger.Facts) (size : Nat) (entry : String) (stack : Nat)
    (safeThm : String) : String :=
  "\n".intercalate ([
    "Millipede assumption ledger (doc/design/trust.md)",
    "",
    s!"program   : {name} -- {desc}",
    s!"externs   : {externsText f (LedgerTarget.of x64Linux).kappa.sys}",
    s!"target    : {x64Linux.name}, relocatable object for the system linker (entry symbol {entry})",
    s!"object    : {size} bytes",
    s!"stack     : {objStackText f.cExts stack}",
    s!"safety    : {if safeThm.isEmpty then "NOT CHECKED" else safeThm ++ " : p.Safe (proved)"}",
    "",
    "== What is proved about these bytes ==",
    "No theorem covers this object. The system linker links it with the C functions, and",
    "Millipede.compile_sound covers only the images that Millipede's own linker writes."] ++
    (if f.cExts.isEmpty then [] else ["", "== Trusted =="] ++ cLines f.cExts)) ++ "\n"

/-- Compiles unit `u` for x64 Linux with options `o` to an object for the system linker, writes it
to `out` and its ledger to `out.ledger.txt`, and returns the object, or the refusal. -/
def UnitOf.emitObject {β : Type} (get : β → Except String Compile.Lowered) (u : UnitOf β)
    (out : String) (o : Compile.Options := {}) : IO (Except String Compile.SysObject) := do
  match u.objectC get o, u.sec? x64Linux.name with
  | .error err, _ => return .error err
  | .ok _, none => return .error s!"compile: the unit {u.name} holds no program for the target {x64Linux.name}"
  | .ok obj, some s =>
    IO.FS.writeBinFile out obj.bytes
    IO.FS.writeFile (out ++ ".ledger.txt")
      (objLedger u.name u.desc (u.facts s) obj.bytes.size obj.entry obj.stack u.safeThm)
    return .ok obj

/-- The options `o` with the entry's callees that the Core inliner leaves called. -/
def Entry.options (e : Entry) (o : Compile.Options) : Compile.Options :=
  { o with opt := { o.opt with noInline := e.noInline } }

/-- Compiles the entry for `t` with options `o` through its unit, as `UnitOf.emit` describes. The
Core inliner leaves the entry's `noInline` callees called. -/
def Entry.emit (e : Entry) (out : String) (t : Target := x64Linux) (o : Compile.Options := {}) :
    IO (Except String Nat) :=
  (e.unitOf (e.options o) [t]).emit Thunk.get out t (e.options o)

/-- Writes the unit file of entry `e` for the targets `ts` under options `o`, with every candidate
lowered, in which the Core inliner leaves the entry's `noInline` callees called. It refuses, and
writes nothing, when the frontend refuses every candidate of a section, and otherwise returns the
file's size. -/
def Entry.writeUnit (e : Entry) (path : String) (ts : List Target := targets)
    (o : Compile.Options := {}) : IO (Except String Nat) := do
  let u := (e.unitOf (e.options o) ts).force
  for s in u.secs do
    if s.code.cands.all (·.2.toBool == false) then
      match s.code.cands.getLast? with
      | some (_, .error err) => return .error err
      | _ => return .error s!"compile: no program for the target {s.target}"
  let b := UnitFile.writeBytes u
  IO.FS.writeBinFile path b
  return .ok b.size

/-- Reads the unit file `path`. -/
def CompUnit.readFile (path : System.FilePath) : IO (Except String CompUnit) :=
  return UnitFile.readBytes (← IO.FS.readBinFile path)

end Millipede
