module

public import Tests.X64Frames
meta import Tests.X64Frames

@[expose] public section

/-!
# Data blocks in x64 frames, run natively

This suite builds a Lin program whose two callees have data blocks of 24 bytes, compiles it with
the x64 backend of `compile` and runs it under `qemu-x86_64 -d cpu,nochain`. `main` has no data and
calls `f`, which writes two words of its block, calls the leaf `g` and reads its block back after
the call, and `g` writes and reads its own block. The exit status must be the value the program
computes, so no frame's slots, save words or return address overlap a block, and `rsp` must be a
multiple of 16 at every `call`, so each frame is rounded over its block and its slots together. A
frame rounded over its slots alone, with the block added after, fails both checks.
-/

namespace Millipede.Tests.X64Blocks

open Millipede Millipede.Tests.X64Frames

/-- `g a` stores `a` and `7` in its block and returns their sum read back; `f x` stores `x` and
`100` in its block, calls `g x` and returns `g x + x + 100` read from its block after the call;
`main` exits with `f 5 = 117`. -/
def blocksProg : Lin.Prog where
  funs := [
    ⟨"g", 8, [.block 1, .store .w64 (.slot 1) 0 (.slot 0), .store .w64 (.slot 1) 16 (.imm 7),
      .load .w64 2 (.slot 1) 16, .load .w64 1 (.slot 1) 0, .bin .add 1 (.slot 1) (.slot 2), .ret],
      [.slot 1], 24⟩,
    ⟨"f", 8, [.block 1, .store .w64 (.slot 1) 8 (.slot 0), .store .w64 (.slot 1) 0 (.imm 100),
      .call 0 [.slot 0] 2, .block 1, .load .w64 3 (.slot 1) 8, .bin .add 2 (.slot 2) (.slot 3),
      .load .w64 3 (.slot 1) 0, .bin .add 2 (.slot 2) (.slot 3), .ret], [.slot 2], 24⟩,
    ⟨"main", 8, [.call 1 [.imm 5] 1, .ext "exit" true 2 [.word (.slot 1)]], [], 0⟩]
  main := 2

/-- The `(rip, rsp)` pairs of a `qemu-x86_64 -d cpu,nochain` log, in order: each `RIP=` line paired
with the `RSP=` seen before it in the same register dump. -/
def ripSp (log : String) : List (Nat × Nat) := Id.run do
  let mut sp := 0
  let mut out : Array (Nat × Nat) := #[]
  for l in log.splitOn "\n" do
    match (l.splitOn "RSP=").drop 1 with
    | s :: _ => sp := (hex (s.toList.take 16)).getD sp
    | [] => pure ()
    match (l.splitOn "RIP=").drop 1 with
    | s :: _ => if let some ip := hex (s.toList.take 16) then out := out.push (ip, sp)
    | [] => pure ()
  return out.toList

/-- The `rsp` before each `call` of a run: a step that pushes one word and transfers more than 16
bytes away is a call. -/
def callSps : List (Nat × Nat) → List Nat
  | (ip, sp) :: (ip', sp') :: rest =>
    let more := callSps ((ip', sp') :: rest)
    if sp' + 8 = sp ∧ ¬ (ip ≤ ip' ∧ ip' < ip + 16) then sp :: more else more
  | _ => []

/-- A seeded bug: the frame of each function `fn` of the allocated program `P` rounded over its
slots and save words alone, with the data words added after, as `alignW (frameW) + dataW` words.
Each `sub rsp` and `add rsp` of `fn`'s frame size `8 * abiW` becomes the seeded size; the result
also gives the number of instructions changed. -/
def seedFrames (P : Lin.Prog) (A : Asm.Prog X64.arch) : Asm.Prog X64.arch × Nat := Id.run do
  let kc := X64.kcUsed (Compile.x64K {}) (Compile.x64C {}) P ({} : Compile.Options).sel
  let mut n := 0
  let mut fs : List (Asm.Fn X64.arch) := []
  for i in List.range A.funs.length do
    let some f := A.funs[i]? | continue
    let some fn := P.funs[i]? | do fs := fs ++ [f]; continue
    let w := X64.abiW kc.1 kc.2 fn
    let w' := X64.alignW (X64.returns fn) (Sel.frameW kc.1 kc.2 fn.frame) + fn.dataW
    let tweak : X64.SI → X64.SI := fun si => match si with
      | .op (.aluRI op .rsp imm) =>
        if imm == UInt32.ofNat (8 * w) && w != w' then .op (.aluRI op .rsp (UInt32.ofNat (8 * w'))) else si
      | _ => si
    let f' : Asm.Fn X64.arch := { f with entry := f.entry.map tweak, blocks := f.blocks.map (·.map tweak) }
    n := n + ((f.entry ++ f.blocks.flatten).zip (f'.entry ++ f'.blocks.flatten)).countP (fun p => p.1 != p.2)
    fs := fs ++ [f']
  return ({ A with funs := fs ++ A.funs.drop fs.length }, n)

/-- The x64 backend of `X64Frames.build`, with `seedFrames` applied to the selected program when
`seed` holds, and the number of instructions the seed changed. -/
def buildWith (seed : Bool) (P0 : Lin.Prog) : Except String (List UInt8 × Nat) := do
  let P ← Compile.x64Prep {} P0
  let A ← Tests.x64Select {} P
  let (A, n) := if seed then seedFrames P A else (A, 0)
  let obj ← Asm.assemble X64.asm A
  let img ← Link.link (Compile.linkConfigW (Compile.x64K {}) (Compile.x64C {}) P) [obj]
  return (← x64Linux.fmt.write img, n)

/-- Builds `blocksProg`, with `seedFrames` when `seed` holds, runs it under qemu and gives the
first check that fails, if any: the exit status `117`, at least the two own calls, and `rsp` a
multiple of 16 at every call. -/
def failure (seed : Bool) : IO (Option String) := do
  match buildWith seed blocksProg with
  | .error e => return some s!"refused: {e}"
  | .ok (bs, n) =>
    if seed && n < 2 then return some s!"the seed changed {n} instructions"
    let f := s!".lake/test-x64blocks-{seed}"
    IO.FS.writeBinFile f ⟨bs.toArray⟩
    IO.setAccessRights f { user := { read := true, write := true, execution := true } }
    let qemu ← Host.qemu .x64
    let log := f ++ ".cpu"
    let q ← IO.Process.output { cmd := qemu, args := #["-one-insn-per-tb", "-d", "cpu,nochain", "-D", log, f] }
    unless q.exitCode == 117 do return some s!"exit status {q.exitCode}"
    let sps := callSps (ripSp (← IO.FS.readFile log))
    unless 2 ≤ sps.length do return some s!"{sps.length} calls"
    unless sps.all (· % 16 == 0) do return some s!"rsp mod 16 at the calls: {sps.map (· % 16)}"
    return none

/-- info: none -/
#guard_msgs in
#eval failure false

-- With `seedFrames`, a frame rounded over its slots alone, `rsp` is misaligned at `f`'s call.
/-- info: some "rsp mod 16 at the calls: [0, 8]" -/
#guard_msgs in
#eval failure true

end Millipede.Tests.X64Blocks
