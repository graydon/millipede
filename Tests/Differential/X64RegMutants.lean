module

public import Millipede.Top.Compile
meta import Millipede.Top.Compile

@[expose] public section

/-!
# x64 register-selector mutants

Each mutant rewrites the x64 assembly program that the register selector of `compile` produced,
before assembly, with the effect of a bug in the selector. The self-test of
`scripts/check/differential.sh` compiles the mutant's functions this way, runs them under qemu and
requires each run to fail. The mutants are these:

* `xreg-no-save` stores no preserved register into the frame, so an entry does not save the
  preserved registers its function writes;
* `xreg-no-save-r15` stores no `r15` into the frame, so a callee that writes `r15` restores it
  from a frame word it never wrote and its caller loses the value it keeps there;
* `xreg-restore-word` restores a location register from the wrong frame word at `ret`;
* `xreg-r10` puts location 0 in `r10`, which holds the second operand and the divisor;
* `xreg-div` puts location 0 in `rdx`, which division and the length of `write` clobber;
* `xreg-syscall` puts location 0 in `rdi`, the first system-call argument;
* `xreg-wrong-reg` makes the copies, operations and stores that read location 0 read the
  register of location 1;
* `xreg-no-move` omits the copy of the first operand into the destination of a two-operand form,
  so `mov d, n; op d, m` becomes `op d, m`;
* `xreg-last-save` skips the last store of a preserved register into the frame in each block, as
  an entry that saves one register too few would;
* `xreg-slot-move` selects a move between two different slot locations as nothing, as a
  selector that took it for a move of a location to itself would;
* `xreg-last-arg` omits the last write of an argument register before each call, in the call's
  block or at the end of the block before it, as a call that took a location live at the
  callee's entry for a dead one would;
* `xreg-clobber` leaves values in caller-saved registers across calls: the allocator ignores the
  clobber sets and the selector skips the clobber check, so a callee that uses `r8 r9 r10`
  destroys its caller's values;
* `xreg-div-clobber` leaves values in `rdx rsi rdi` across a division or remainder, which
  destroys them: the allocator, with caller-saved locations only and `r8 r9 r10` kept from every
  value, ignores the clobber set of `udiv` and `umod`, and the selector skips the clobber check;
* `xreg-sys-clobber` likewise leaves values in `rdi rsi rdx` across a system call (the allocator
  ignores the extern call's clobber set and its operand restriction);
* `xreg-res-clobber` likewise leaves a value in `rdx`, result register 2, across a call, whose
  result delivery (or callee) overwrites it;
* `xreg-pmove` emits each run of register copies of a block in reverse order, as a parallel move
  sequentialised without regard to which move reads a register another one writes;
* `xmem-disp` takes 8 from the displacement of every data load `[a + off]` with `off ≥ 8`,
  so that it reads the word before, as a selector that put the wrong offset
  into the displacement would;
* `xmem-base` drops `main`'s `lea x, [rsp + d]` that loads the address of its data block, which
  holds the root, so that the root's address is never loaded;
* `xstore-imm` keeps the low 16 bits of a word store's immediate and halves a byte store's,
  as an immediate truncated wrongly;
* `xcmp-imm` compares with an immediate one too large;
* `xcmp-signed` selects signed comparisons for unsigned ones (`setl`/`setle` for `setb`/`setbe`);
* `xidop-trunc` takes `band x, a, 0xFF` for an identity operation (`RegAlloc.idOps` with a wrong
  `BinOp.rightId`), so that byte arithmetic is no longer truncated;
* `xmem-index` puts `rax` in place of the address register of every data load and word store, as
  a selector that named the wrong register for the address would;
* `xreg-jump-fall` selects every forward jump over code that is not silent as nothing
  (`fallJumps`), so that the code falls into what the jump skipped;
* `xjcmp-cond` jumps on the condition of a comparison instead of its opposite, so that a `jcmp`
  jumps exactly when it should fall through;
* `xjcmp-signed` jumps on signed conditions for unsigned ones (`jge`/`jg`/`jl`/`jle` for
  `jae`/`ja`/`jb`/`jbe`);
* `xbr-drop` leaves out the last comparison of every `jcmp` of two or more (`dropCmp`);
* `xbr-thread` threads every `jmp` and the taken edge of every `jcmp` through the jump at its
  target, or after the ticks and moves of a register to itself there, whether that jump is taken
  or not (`threadAll`).

A location in `r11`, which `syscall` clobbers on hardware, is not tested here, because
`qemu-x86_64` does not clobber it.
-/

namespace Millipede.Tests.Differential

open Millipede X64

/-- The Lin program with every forward jump over code that is not silent replaced by a jump to the
next position, which the selector takes for a silent jump and selects as nothing, so the code
falls into what the jump skipped, as a selector that took such a jump for a silent one would
(`areg-jump-fall`, `xreg-jump-fall`). -/
def fallJumps (P : Lin.Prog) : Lin.Prog :=
  { P with funs := P.funs.map fun fn => { fn with code := fn.code.zipIdx.map fun
    | (.jmp l, pc) => if pc + 1 < l && !Sel.jumpSilent fn.code pc l then .jmp (pc + 1) else .jmp l
    | (i, _) => i } }

/-- The Lin program with the last comparison of every `jcmp` of two or more left out, as a
pass that made a conjunction's condition from one side only would (`abr-drop`, `xbr-drop`). -/
def dropCmp (P : Lin.Prog) : Lin.Prog :=
  { P with funs := P.funs.map fun fn => { fn with code := fn.code.map fun
    | .jcmp (c :: cs) l => .jcmp (c :: cs.dropLast) l
    | i => i } }

/-- The Lin program with every `jmp` and the taken edge of every `jcmp` threaded through the
`jcmp` or `jz` at its target, as a pass that threaded a jump without knowing that the second jump
is taken would (`abr-thread`, `xbr-thread`). The second jump may follow ticks and moves of a
register to itself, which select as nothing. -/
def threadAll (P : Lin.Prog) : Lin.Prog :=
  let rec find (code : List Lin.Instr) : Nat → Nat → Option Nat
    | 0, _ => none
    | n + 1, l => match code[l]? with
      | some (.jcmp _ l₂) | some (.jz (.slot _) l₂) => some l₂
      | some (.tick _) => find code n (l + 1)
      | some (.mov x (.slot y)) => if x == y then find code n (l + 1) else none
      | _ => none
  let thr (code : List Lin.Instr) (l : Nat) : Nat := (find code 8 l).getD l
  { P with funs := P.funs.map fun fn => { fn with code := fn.code.map fun
    | .jcmp cs l => .jcmp cs (thr fn.code l)
    | .jmp l => .jmp (thr fn.code l)
    | i => i } }


/-- Renames the registers of an instruction, memory bases included. -/
def xMapReg (f : Reg → Reg) : Instr → Instr
  | .movRR d s => .movRR (f d) (f s)
  | .movRI d imm => .movRI (f d) imm
  | .load d m => .load (f d) (mapMem m)
  | .store m s => .store (mapMem m) (f s)
  | .load8 d m => .load8 (f d) (mapMem m)
  | .store8 m s => .store8 (mapMem m) (f s)
  | .storeI m v => .storeI (mapMem m) v
  | .store8I m v => .store8I (mapMem m) v
  | .lea d m => .lea (f d) (mapMem m)
  | .aluRR op d s => .aluRR op (f d) (f s)
  | .aluRI op d imm => .aluRI op (f d) imm
  | .imul d s => .imul (f d) (f s)
  | .div s => .div (f s)
  | .shiftCL op d => .shiftCL op (f d)
  | .setcc c d => .setcc c (f d)
  | .movzx d s => .movzx (f d) (f s)
  | i => i
where
  mapMem : X64.Mem → X64.Mem
    | .base b d => .base (f b) d
    | .sib b i d => if h : f i.1 = .rsp then .sib b i d else .sib (f b) ⟨f i.1, h⟩ d
    | m => m

/-- Whether `r` is one of the location registers. -/
def xIsLoc (r : Reg) : Bool :=
  r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15, .r8, .r9, .r10, .rdi, .rsi, .rdx]

/-- Whether a displacement is negative, as in `[rsp - n]`, a word of a callee frame below `rsp`. -/
def negDisp (d : UInt32) : Bool := d ≥ 0x80000000

/-- A register-selector mutant, which rewrites each block, with the functions it is run on. -/
structure XRegMutant where
  name : String
  funcs : List String
  block : List SI → List SI

/-- The clobber mutants' allocation under options `o`: the numbers of preserved and caller-saved
locations and the classes with part of the clobber sets left out; the selector then skips the
clobber check. -/
def XRegMutant.classes (m : XRegMutant) (o : Compile.Options) :
    Option (Nat × Nat × RegAlloc.Alloc.Classes) :=
  let k := Compile.x64K o
  let c := Compile.x64C o
  let cl := Compile.x64Cls o c
  if m.name == "xreg-clobber" then some (k, c, { cl with kill := fun _ => ([], []) })
  else
  -- `r8 r9 r10` are kept from every value, so that values go to `rdi rsi rdx`
  let only (cross : List Nat) (i : Lin.Instr) : List Nat × List Nat := (cross, (cl.kill i).2 ++ [0, 1, 2])
  if m.name == "xreg-div-clobber" then some (k, c, { cl with kill := fun i => match i with
    | .bin .udiv .. | .bin .umod .. => only [] i
    | i => only (cl.kill i).1 i })
  else if m.name == "xreg-sys-clobber" then some (k, c, { cl with kill := fun i => match i with
    | .ext .. => ([], [0, 1, 2])
    | i => only (cl.kill i).1 i })
  else if m.name == "xreg-res-clobber" then some (k, c, { cl with kill := fun i => match i with
    | .call .. => only ((List.range 6).erase 5) i
    | i => only (cl.kill i).1 i })
  else none

/-- A rewrite of each plain instruction. -/
def xPerInstr (f : Instr → List Instr) (is : List SI) : List SI :=
  is.flatMap fun
    | .op i => (f i).map .op
    | si => [si]

/-- Whether a register is a preserved one, which a function's entry saves when it writes it. -/
def xIsPreserved (r : Reg) : Bool := r ∈ [Reg.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Whether the instruction stores a preserved register into the frame, `mov [rsp + n], reg`, as
the save of an entry does. -/
def isSave : SI → Bool
  | .op (.store (.base .rsp d) r) => xIsPreserved r && !negDisp d
  | _ => false

/-- Drops the last save of a block. -/
def xDropLastSave (is : List SI) : List SI :=
  match (is.zipIdx.filter (isSave ·.1)).getLast? with
  | some (_, n) => is.eraseIdx n
  | none => is

/-- Whether a register is one of the argument registers `rdi rsi rdx rcx r8 r9`. -/
def xIsArg (r : Reg) : Bool := r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- Whether an instruction writes one of the argument registers `rdi rsi rdx rcx r8 r9`. -/
def xWritesArg : Instr → Bool
  | .movRR d _ | .movRI d _ | .load d _ | .lea d _ => xIsArg d
  | _ => false

/-- Drops the instruction right before a `call` when it writes an argument register, which is the
last register argument. -/
def xDropLastArg : List SI → List SI
  | .op i :: .call r :: rest => if xWritesArg i then .call r :: rest else .op i :: .call r :: rest
  | .lea d a :: .call r :: rest => if xIsArg d then .call r :: rest else .lea d a :: .call r :: rest
  | i :: rest => i :: xDropLastArg rest
  | [] => []

/-- Drops the last instruction of the last non-empty block before each call's block when it writes
an argument register: the moves of a call's arguments into their registers are in the blocks
before the call when the call's own block has none left to make. -/
def xDropLastArgB (bs : List (List SI)) : List (List SI) :=
  (go bs.reverse false).reverse
where
  /-- The blocks in reverse order, where `pending` says that a call's block follows with only
  empty blocks between. -/
  go : List (List SI) → Bool → List (List SI)
    | [], _ => []
    | b :: rest, pending =>
      let isCall := match b with
        | .call _ :: _ => true
        | _ => false
      if pending && !b.isEmpty then
        let b' := match b.getLast? with
          | some (.op i) => if xWritesArg i then b.dropLast else b
          | some (.lea d _) => if xIsArg d then b.dropLast else b
          | _ => b
        b' :: go rest isCall
      else b :: go rest (isCall || (pending && b.isEmpty))

/-- Drops `mov d, n`, for a location register `d`, right before a two-operand form on `d`. -/
def dropMove : List SI → List SI
  | .op (.movRR d n) :: .op (.aluRR op d' m) :: rest =>
    if xIsLoc d && d == d' && op != .cmp then .op (.aluRR op d' m) :: dropMove rest
    else .op (.movRR d n) :: dropMove (.op (.aluRR op d' m) :: rest)
  | .op (.movRR d n) :: .op (.imul d' m) :: rest =>
    if xIsLoc d && d == d' then .op (.imul d' m) :: dropMove rest
    else .op (.movRR d n) :: dropMove (.op (.imul d' m) :: rest)
  | i :: rest => i :: dropMove rest
  | [] => []

/-- Reverses each run of two or more register copies `mov r, r'`. -/
def xRevMoves (is : List SI) : List SI :=
  let isMv : SI → Bool := fun
    | .op (.movRR _ _) => true
    | _ => false
  let rec go : List SI → List SI → List SI
    | [], run => run
    | i :: rest, run => if isMv i then go rest (i :: run) else run ++ i :: go rest []
  go is []

def xregMutants : List XRegMutant := [
  ⟨"xreg-no-save", ["addClamp", "clamp3", "lcg"], fun is => is.filter (!isSave ·)⟩,
  ⟨"xreg-no-save-r15", ["hpNest"], fun is => is.filter fun
    | .op (.store (.base .rsp d) .r15) => negDisp d
    | _ => true⟩,
  ⟨"xreg-restore-word", ["addClamp", "arith", "cmps"], xPerInstr fun
    | .load r (.base .rsp d) =>
      if xIsLoc r && !negDisp d then [.load r (.base .rsp (d + 8))] else [.load r (.base .rsp d)]
    | i => [i]⟩,
  ⟨"xreg-r10", ["arith", "cmps", "divmod"],
    xPerInstr fun i => [xMapReg (fun r => if r = .rbx then .r10 else r) i]⟩,
  ⟨"xreg-div", ["divmod", "divc", "sRev"],
    xPerInstr fun i => [xMapReg (fun r => if r = .rbx then .rdx else r) i]⟩,
  ⟨"xreg-syscall", ["divc", "sLoop", "sRev"],
    xPerInstr fun i => [xMapReg (fun r => if r = .rbx then .rdi else r) i]⟩,
  ⟨"xreg-wrong-reg", ["addClamp", "arith", "cmps"], xPerInstr fun
    | .movRR d s => [.movRR d (if s = .rbx then .rbp else s)]
    | .aluRR op d s => [.aluRR op d (if s = .rbx then .rbp else s)]
    | .imul d s => [.imul d (if s = .rbx then .rbp else s)]
    | .store m s => [.store m (if s = .rbx then .rbp else s)]
    | i => [i]⟩,
  ⟨"xreg-no-move", ["cmps", "mop", "mEnum"], dropMove⟩,
  ⟨"xreg-last-save", ["clamp3", "mEnum", "mop"], xDropLastSave⟩,
  ⟨"xreg-slot-move", ["dRetMid", "ovWord", "pressure"], fun
    | [.op (.load .rax (.base .rsp d₁)), .op (.store (.base .rsp d₂) .rax)] =>
      if d₁ == d₂ || negDisp d₁ || negDisp d₂ then
        [.op (.load .rax (.base .rsp d₁)), .op (.store (.base .rsp d₂) .rax)]
      else []
    | b => b⟩,
  ⟨"xreg-last-arg", ["clamp3", "hpCall", "lcg"], xDropLastArg⟩,
  ⟨"xreg-clobber", ["hpCall", "clamp3", "lcg"], id⟩,
  ⟨"xreg-div-clobber", ["divmod", "divc", "sRev"], id⟩,
  ⟨"xreg-sys-clobber", ["addClamp", "arith", "cmps"], id⟩,
  ⟨"xreg-res-clobber", ["hpCall", "pRet", "sLoop"], id⟩,
  ⟨"xreg-pmove", ["divmod", "divc", "mop"], xRevMoves⟩,
  ⟨"xmem-disp", ["mBump", "sRev", "bCopy"], xPerInstr fun
    | .load d (.base b e) => [.load d (.base b (if b != .rsp && e ≥ 8 then e - 8 else e))]
    | .load8 d (.base b e) => [.load8 d (.base b (if b != .rsp && e ≥ 8 then e - 8 else e))]
    | i => [i]⟩,
  -- `compileXRegMut` drops the instruction from `main` alone, so the rewrite of each block is the identity
  ⟨"xmem-base", ["mBump", "sRev", "bCopy"], id⟩,
  ⟨"xmem-index", ["mBump", "sRev", "bCopy"], xPerInstr fun
    | .load d (.base b e) => [.load d (.base (if b == .rsp then b else .rax) e)]
    | .load8 d (.base b e) => [.load8 d (.base (if b == .rsp then b else .rax) e)]
    | .store (.base b e) r => [.store (.base (if b == .rsp then b else .rax) e) r]
    | i => [i]⟩,
  ⟨"xstore-imm", ["svTok", "bTok", "ovByte"], xPerInstr fun
    | .storeI m v => [.storeI m (v &&& 0xFFFF)]
    | .store8I m v => [.store8I m (v >>> 1)]
    | i => [i]⟩,
  ⟨"xidop-trunc", ["ovByte", "bOps", "bTok"], id⟩,
  ⟨"xcmp-imm", ["arith", "cmps", "lcg"], xPerInstr fun
    | .aluRI .cmp d v => [.aluRI .cmp d (v + 1)]
    | i => [i]⟩,
  ⟨"xcmp-signed", ["arith", "cmps", "lcg"], xPerInstr fun
    | .setcc .b d => [.setcc .l d]
    | .setcc .be d => [.setcc .le d]
    | i => [i]⟩,
  ⟨"xreg-jump-fall", ["addClamp", "cmps", "clamp3"], id⟩,
  ⟨"xjcmp-cond", ["cmps", "collatz", "rangeSum"], fun is => is.map fun
    | .jcc c r => if c == .e then .jcc c r else .jcc c.not r
    | i => i⟩,
  ⟨"xjcmp-signed", ["cmps", "minmax", "rangeSum"], fun is => is.map fun
    | .jcc .ae r => .jcc .ge r
    | .jcc .a r => .jcc .g r
    | .jcc .b r => .jcc .l r
    | .jcc .be r => .jcc .le r
    | i => i⟩,
  ⟨"xbr-drop", ["rangeSum", "bTok", "cmps"], id⟩,
  ⟨"xbr-thread", ["rangeSum", "collatz", "nest"], id⟩]

/-- The Lin program with every `band x, a, 0xFF` taken for an identity operation (`xidop-trunc`). -/
def xIdopTrunc (P : Lin.Prog) : Lin.Prog :=
  { P with funs := P.funs.map fun fn => { fn with code := fn.code.map fun
    | .bin .band x a (.imm 0xFF) => .mov x a
    | i => i } }

/-- The x64 pipeline of options `o`, with each block of the selected program rewritten by a
register-selector mutant. -/
def compileXRegMut (o : Compile.Options) (m : XRegMutant) (p : Program) :
    Except String ByteArray := do
  -- the slot-move mutant runs with caller-saved locations only and without shared locations for
  -- copies, where these functions move between slots
  let o := if m.name == "xreg-slot-move" then { o with regs := some 0, copies := false } else o
  if Compile.checks p = false then throw "checks"
  let fp ← Flat.lower p
  let k := Compile.x64K o
  let c := Compile.x64C o
  -- the clobber mutants try caller-saved registers first, so that callees use them too
  let (P, A) ← match m.classes o with
    | some (k', c', cl) =>
      let P ← Compile.prep o { cl with callerFirst := some true } (Lin.linearize fp p.mainData)
      pure (P, ← Sel.select (X64.selector k' c' o.sel (RegAlloc.Live.of P) {} (Sel.fnSym P.main) P) P)
    | none =>
      let P ← Compile.x64Prep o (Lin.linearize fp p.mainData)
      let P := if m.name == "xidop-trunc" then xIdopTrunc P else P
      let P := if m.name == "xreg-jump-fall" then fallJumps P else P
      let P := if m.name == "xbr-drop" then dropCmp P else P
      let P := if m.name == "xbr-thread" then threadAll P else P
      pure (P, ← X64.selectFb k c P o.sel)
  -- the displacement of `main`'s data block, at which `xmem-base` drops the `lea` of its address
  let mainDisp : Option UInt32 := P.funs[P.main]?.map fun fn => UInt32.ofNat (8 * X64.dataOff k c fn)
  let dropBase (is : List SI) : List SI := is.filter fun
    | .op (.lea _ (.base .rsp d)) => !(m.name == "xmem-base" && some d == mainDisp)
    | _ => true
  let A' : Asm.Prog X64.arch := { A with funs := A.funs.mapIdx fun i f =>
    let mb (is : List SI) : List SI := if i == A.main then dropBase (m.block is) else m.block is
    let blocks := f.blocks.map mb
    { f with entry := mb f.entry,
             blocks := if m.name == "xreg-last-arg" then xDropLastArgB blocks else blocks } }
  let obj ← X64.assemble A'
  let img ← Link.link (Compile.linkConfig P) [obj]
  let bs ← x64Linux.fmt.write img
  pure ⟨bs.toArray⟩

end Millipede.Tests.Differential
