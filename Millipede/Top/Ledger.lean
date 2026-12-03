module

public import Millipede.Top.Compile

@[expose] public section

/-!
# The assumption ledger

`ledger` renders the trust table for one compiled image. It names the program and its externs,
the target and its models, the theorem that covers the bytes and the open claims it depends on,
the quantities it bounds, which are the stack bytes and the instructions per reactor step, and
what is trusted and what is checked. `mpc` writes the ledger next to the bytes.

The trust table is described in doc/design/trust.md.
-/

namespace Millipede

/-- The extern symbols that a term calls, with repetitions. -/
def Exp.externs : {varTypes : List Ty} → {t : Ty} → Exp [] varTypes t → List String
  | _, _, .atom _ => []
  | _, _, .let_ e₁ e₂ => e₁.externs ++ e₂.externs
  | _, _, .ite _ e₁ e₂ => e₁.externs ++ e₂.externs
  | _, _, .prim _ _ => []
  | _, _, .callB _ body _ => body.externs
  | _, _, .ok _ => []
  | _, _, .err _ => []
  | _, _, .match_ _ eE eO => eE.externs ++ eO.externs
  | _, _, .ext sig _ => [sig.sym]
  | _, _, .extMut sig _ k => sig.sym :: k.externs
  | _, _, .mk _ _ => []
  | _, _, .read _ => []
  | _, _, .assign _ _ k => k.externs
  | _, _, .case _ _ eP eQ => eP.externs ++ eQ.externs
  | _, _, .put _ _ _ k => k.externs
  | _, _, .take (dflt := _) _ _ k => k.externs
  | _, _, .borrowShr _ body k => body.externs ++ k.externs
  | _, _, .borrowMut _ body k => body.externs ++ k.externs
  | _, _, .borrowMut2 _ body k => body.externs ++ k.externs
  | _, _, .callRefB _ _ body _ k => body.externs ++ k.externs
  | _, _, .guard _ => []
  | _, _, .loop _ _ _ c body k => c.externs ++ body.externs ++ k.externs

/-- Removes repetitions, keeping the first occurrence. -/
def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The extern symbols that a program calls, each once. -/
def Program.externs (p : Program) : List String := dedup (p.init.externs ++ p.step.externs)

/-- The open claims that the theorem covering the bytes of a program depends on. There are none,
because `compile_sound` covers every image `compile` produces without hypotheses. -/
def openClaims : List (String × String) := []

/-- What the ledger says about a target. It names the theorem that covers the target's images and
whether that theorem has hypotheses, the target's models, the frame and cost models, the
stack-pointer register, and the trust statements of the target, each of which names its evidence.
`Tests/Ledger.lean` checks that every script and test file named exists. -/
structure LedgerTarget where
  thm : String
  /-- the hypotheses of the theorem beyond those of `CompileSound.Statement` -/
  hyp : String := "no hypotheses"
  isa : String
  abi : String
  /-- the executable format and its loader model -/
  fmt : String
  /-- the file of the loader model -/
  loaderFile : String
  phi : FrameModel
  phiName : String
  kappa : CostModel
  kappaName : String
  sp : String
  abiText : List String
  /-- the ISA model and its evidence -/
  isaText : List String
  /-- how the images are run, and whether a model run is compared with the source -/
  runText : List String
  /-- the loader model's page, stack top and user-space top -/
  loaderText : List String
  /-- the modules in which `bv_decide` is used, which are those `#audit` allows it in -/
  trustedEnc : String

/-- The ledger's view of a target, which is that of `x64Linux`. -/
def LedgerTarget.of (_t : Target) : LedgerTarget :=
  { thm := "Millipede.compile_sound", isa := "Millipede.X64.isa",
    abi := "Millipede.X64.linux", fmt := "static ELF64 Millipede.Elf.x64Linux",
    loaderFile := "Millipede/Object/Elf/Load.lean", phi := X64.frameModel,
    phiName := "X64.phi", kappa := X64.costModel, kappaName := "X64.kappa", sp := "rsp",
    abiText := [
      "- ABI model Millipede.X64.linux: exit = syscall 60 (rdi), write = syscall 1 (rdi, rsi, rdx),",
      "  read = syscall 0 (rdi, rsi, rdx; the kernel writes the bytes the oracle supplies to [rsi, rsi + rdx));",
      "  result in rax; all registers 0 at entry except rsp."],
    isaText := [
      "- ISA model (Millipede/Target/X64/*): x64 subset, canonical encodings only. Evidence: objdump cross-check",
      "  (scripts/targets/x64-encode-check.sh) and co-simulation with qemu (scripts/targets/cosim.sh)."],
    runText := [
      "  Evidence: scripts/check/mpc-check.sh runs the images under qemu; Tests/Top.lean compares the model run with the source."],
    loaderText := [
      "  - the OS page size is 4096 (2^abi.pageBits);",
      "  - the stack is the PT_GNU_STACK p_memsz bytes (rounded up to pages, at most 4 MiB) directly below",
      "    0x7ffffffff000; address randomisation is not modelled (Linux grows the stack on demand up to RLIMIT_STACK);",
      "  - segments start at or above mmap_min_addr = 0x10000 and end below the user-space top 2^47 - 2^12;"],
    trustedEnc := "the AArch64 encode/decode lemmas of Millipede/Target/A64/Word.lean and Decode.lean, none of which this theorem depends on" }

/-- The backend passes that the ledger names for `t` under options `o`, which are the allocation
with its kind of locations and the selector, as the backend runs them. -/
def backendText (_t : Target) (o : Compile.Options) : String :=
  let k := Compile.x64K o
  let c := Compile.x64C o
  let regs := ["rbx", "rbp", "r12", "r13", "r14", "r15"].take k
  let cs := s!" and {c} caller-saved register locations ({" ".intercalate (["r8", "r9", "r10", "rdi", "rsi", "rdx"].take c)}, not live across an instruction that destroys them)"
  let alloc := s!"validated register allocation with {k} register locations {" ".intercalate regs}{cs}, the rest frame slots (RegAlloc.check, a refused proposal is not used), "
  let sel := s!"select (X64.select {k} {c}; if it refuses, allocation again with {k} and no caller-saved register locations, then X64.select {k} {c}, X64.select {k} 0 or slot locations)"
  alloc ++ sel

/-- What the ledger says about the program, computed from the source by `Ledger.Facts.of`: its
extern symbols, the size of `main`'s data block, its stack bound, the instructions of its reactor steps 0
and 1 under the target's models and the C functions it calls. This is data. -/
structure Ledger.Facts where
  /-- the extern symbols, each once -/
  externs : List String
  /-- the bytes of `main`'s data block, `p.mainData` -/
  mainData : Nat
  /-- the stack bound in bytes, `p.stackOwn` under the target's frame model -/
  stack : Nat
  /-- the instructions of reactor step 0 for the oracle answering 0 -/
  cost0 : Nat
  /-- the instructions of reactor step 1 for the oracle answering 0 -/
  cost1 : Nat
  /-- the C functions called, each with what the program assumes about it -/
  cExts : List (String × CExt) := []

/-- The ledger's facts about `p` for target `t`, with the instructions counted for the oracle
answering 0. -/
def Ledger.Facts.of (p : Program) (t : Target) : Ledger.Facts :=
  let L := LedgerTarget.of t
  let oracle0 : Oracle := ⟨fun _ _ => ⟨0, [], 0⟩⟩
  { externs := p.externs, mainData := p.mainData,
    stack := p.stackOwn L.phi, cost0 := p.stepCost 0 oracle0 L.kappa,
    cost1 := p.stepCost 1 oracle0 L.kappa, cExts := p.cExts }

/-- The stack size that the image `b` compiled for `t` asks for, as the loader model's parser reads
it from the file. `compile_stack_tight` proves that the machine's stack stays within the stack
size of the image that `compile` writes. -/
def imageStack (_t : Target) (b : ByteArray) : Option Nat :=
  (Elf.parse Elf.Config.x64Linux X64.linux.pageBits X64.linux.stackTop b.data.toList).map
    (·.stackSize)

/-- The theorem that bounds the stack of an image compiled for `t` by the image's stack size. -/
def stkThm (_t : Target) : String := "Millipede.compile_stack_tight"

/-- The ledger's trusted statements about the C functions `cs`: each takes at most its declared
cost and stack, and a function without one leaves the program's work or stack without a bound. -/
def cLines (cs : List (String × CExt)) : List String :=
  if cs.isEmpty then [] else
  let names (f : CExt → Bool) := ", ".intercalate (cs.filter (f ·.2) |>.map (·.1))
  ["- C functions (Millipede/Extern/CExt.lean): each C function listed with the externs takes at most its",
   "  declared cost in instructions and at most its declared stack in bytes, counted from the stack pointer",
   "  at the call with everything it calls included; the oracle gives its result and the bytes it writes."] ++
  (if cs.all (·.2.cost.isSome) then []
   else [s!"- Work unbounded: no declared cost for {names (·.cost.isNone)}."]) ++
  (if cs.all (·.2.stack.isSome) then []
   else [s!"- Stack unbounded: no declared stack for {names (·.stack.isNone)}."])

/-- The ledger's line of extern symbols of the facts `f`: each C function with its declared cost
and stack, and each other extern with the kernel cost `sys` declares for it. -/
def externsText (f : Ledger.Facts) (sys : SysCost) : String :=
  if f.externs.isEmpty then "none" else ", ".intercalate (f.externs.map fun e =>
    match f.cExts.lookup e with
    | some x => s!"{e} (C function, cost {x.costText}, stack {x.stackText})"
    | none => s!"{e} (kernel {sys.describe e})")

/-- The ledger for the instance `name` described by `desc`, with the facts `f`, compiled for `t`
to `size` bytes whose image asks for `stk` bytes of stack. `safeThm` names the proof of `p.Safe`
that the driver checked, `o` gives the compiler's options and `opt` the Core passes that ran. -/
def ledgerOf (name desc : String) (f : Ledger.Facts) (size : Nat) (safeThm : String := "")
    (t : Target := x64Linux) (o : Compile.Options := {}) (opt : String := "none")
    (stk : Option Nat := none) : String :=
  let L := LedgerTarget.of t
  let dflt := o.regs == ({} : Compile.Options).regs && o.opt == Opt.Config.all
  let L := if dflt then L else { L with thm := "Millipede.compileWith_sound" }
  let comp := if dflt then "compile"
    else s!"(compileWith \{ regs := {o.regs}, opt := {o.opt.on} })"
  let cexts := f.cExts
  let costModel := L.kappa
  let costLines : List String := [
    s!"  - instructions: reactor step 0 (init) <= {f.cost0}, every later step <= {f.cost1}",
    s!"    (for the oracle answering 0; the bound p.stepCost k omega {L.kappaName} is per oracle)",
    "    and the machine's work adds the kernel's declared cost of each system call the step makes",
    s!"    (cost model {L.kappaName}: atom {costModel.atom}, let {costModel.let_}, ite {costModel.ite}, prim {costModel.prim}, div {costModel.div}, loop {costModel.loop}, iter {costModel.iter}, call {costModel.call}, ctor {costModel.ctor}, match {costModel.match_}, ext {costModel.ext}, word {costModel.word}, place {costModel.place}, mem {costModel.mem})",
    s!"  (compile checked the instruction budget of the selected code against {L.kappaName}.)"]
  let thm : List String := [
      "pipeline  : values in the stack block of their activation, root in main's block: lower, linearize,",
      s!"            {backendText t o},",
      "            budget check, assemble, link, write;",
      s!"            main's data block {f.mainData} bytes",
      "",
      "== What is proved about these bytes ==",
      s!"{L.thm} ({L.hyp}): the {if L.hyp == "no hypotheses" then "full " else ""}statement CompileSound.Statement {comp}",
      s!"  {t.name} (Millipede/Top/Statement.lean). Lawfulness holds by construction: every lens, constructor",
      "  and split of the program carries a certificate that it agrees with the byte layout, which compile",
      "  checked (Exp.certified; Millipede.compile_lawful). With the program's safety, the bytes load, and",
      "  for every oracle the machine never gets stuck, its event trace equals the source trace p.events,",
      (match stk with
       | some n =>
         s!"  {L.sp} stays within the image's stack size of {n} bytes below its start ({if dflt then stkThm t else "Millipede.compileWith_stack_of_backend"}), " ++
           s!"which is at most p.stackOwn {L.phiName} = {f.stack}, and:"
       | none =>
         if cexts.all (·.2.stack.isSome) then
           s!"  {L.sp} stays within p.stackOwn {L.phiName} = {f.stack} bytes below its start, and:"
         else s!"  {L.sp} has no stack bound, because a C function listed with the externs declares no stack, and:")] ++
      costLines ++ [
      "  compile also checked (decidably): the lowered fragment (Exp.memOk; references are pointers,",
      "  justified by the borrow checker Program.wf, which implies the block rule), the certificates of",
      "  the building blocks (Exp.certified); the Lin stack bound <= p.stackOwn is a theorem",
      "  (Lin.linearize_stackOwn)."]
  let lines : List String := [
    "Millipede assumption ledger (doc/design/trust.md)",
    "",
    s!"program   : {name} -- {desc}",
    s!"externs   : {externsText f costModel.sys}",
    s!"target    : {t.name} (ISA model {L.isa}, ABI model {L.abi}, {L.fmt})",
    s!"image     : {size} bytes",
    s!"optimised : {opt} (Core passes; the theorem covers every configuration)",
    s!"safety    : {if safeThm.isEmpty then "NOT CHECKED" else safeThm ++ " : p.Safe (proved; the premise of compile_sound)"}"] ++
    thm ++ [
    "",
    "== Open claims (doc/open-claims.md) =="] ++
    (if openClaims.isEmpty then ["none"] else openClaims.map (fun (n, d) => s!"- {n}: {d}")) ++ [
    "",
    "== Trusted ==",
    s!"- Lean kernel. bv_decide is used only in {L.trustedEnc}; #audit refuses it in any other module and",
    "  scripts/check/audit.sh lists the lemmas the theorem depends on.",
    "- Lean's compiler and runtime, to execute `compile` (these bytes come from running it natively)."] ++
    L.runText ++ L.isaText ++ L.abiText ++ [
    s!"- Loader / process-entry model ({L.loaderFile}):"] ++ L.loaderText ++ [
    "    a segment's bytes beyond its file size are zero (.bss);",
    "  - argv/envp/auxv and the vDSO are not modelled (the program never reads them).",
    "- Extern bindings: the oracle answers `write` and `read` with an arbitrary result word and `read` with",
    "  arbitrary bytes (any oracle is allowed, so every OS answer, every input, is covered); `exit` ends the trace.",
    "- Kernel costs (Millipede/Extern/SysCost.lean, SysCost.std): the kernel's work for each extern call is at",
    "  most its declared bound, listed with the externs above; the machine model does not run the kernel.",
    "- The statement: CompileSound.Statement (Millipede/Top/Statement.lean). Review."] ++
    cLines cexts ++ [
    "",
    "== Not trusted (proved) ==",
    "mp def elaboration (each function re-checked by the kernel), lower (the open claims above, if any),",
    "linearize, the register-allocation checker (the allocator itself is untrusted: a proposal the checker",
    "refuses is not used), select, assemble, link, the writer, the arena library (Millipede/Lib)."]
  "\n".intercalate lines ++ "\n"

/-- The ledger for program `p`, the instance `name` described by `desc`, compiled for `t` to
`size` bytes, as `ledgerOf` renders it with the facts of `p`. -/
def ledger (name desc : String) (p : Program) (size : Nat) (safeThm : String := "")
    (t : Target := x64Linux) (o : Compile.Options := {}) (opt : String := "none") : String :=
  ledgerOf name desc (Ledger.Facts.of p t) size safeThm t o opt

end Millipede
