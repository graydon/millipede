module

public import Millipede.Top.SoundA64
public import Millipede.Object.ElfRel.Objects
public import Millipede.Object.SplitSame

@[expose] public section

/-!
# Programs split over several objects

`compileSplit o n grp` compiles a program as `compileWith o` does up to instruction selection.
It then assembles the selected program's functions into `n` objects, function `i` into object
`grp i` and the data items and regions into the last object, links the objects with Millipede's
linker and writes the executable. Each object exports the symbols that another object refers to,
so a call into another object is a relocation against the callee's global symbol, and the data
region is defined in one object and referenced by the others. The objects call one another with
the compiler's internal calling convention, which is not an interface between separately compiled
code, so a split only tests the linker and its laws, and no driver offers it.

`compileSplit_sound` says that every split executable has all the properties that
`compile_sound` states, for both targets and every split. The proof is that of `compile_sound`,
because a backend's laws hold for any objects of the selected program, and the objects of a split
are objects of it.

A split whose groups follow the order of the functions gives exactly the executable of the whole
program, which `compileSplit_same` proves: the objects' code follows one another without padding,
so every function lands at the address it has in the whole program, and the data items and
regions, in the last object, land at theirs. A scattered split gives a different executable,
whose text holds the same functions in another order, each resolved at its own address. The tests
check that its segments have the whole program's addresses and sizes, and that its read-only and
read-write segments are the whole program's.
-/

namespace Millipede

namespace Compile

/-- The pipeline of backend `B` with the selected program's functions split over `n` objects by
`grp`, linked and written. -/
def splitBytesOf (B : Backend) (p : Program) (n : Nat) (grp : Nat → Nat) :
    Except String (List UInt8) := do
  let (objs, cfg) ← splitOf B p n grp
  let img ← Link.link cfg objs
  B.target.fmt.write img

/-- What a successful split pipeline did, pass by pass. -/
theorem splitBytesOf_spec {B : Backend} {p : Program} {n : Nat} {grp : Nat → Nat}
    {bs : List UInt8} (h : splitBytesOf B p n grp = .ok bs) :
    ∃ fp A objs img, checks p = true ∧ Flat.lower p = .ok fp ∧
      B.select (B.prep (Lin.linearize fp p.memBytes)) = .ok A ∧
      B.budgetOk (B.prep (Lin.linearize fp p.memBytes)) = true ∧
      Asm.assembleSplit B.asm A n grp = .ok objs ∧
      Link.link (B.linkConfig (B.prep (Lin.linearize fp p.memBytes))) objs = .ok img ∧
      B.target.fmt.write img = .ok bs := by
  unfold splitBytesOf at h
  obtain ⟨⟨objs, cfg⟩, h1, h⟩ := Link.bind_ok h
  obtain ⟨img, hk, hw⟩ := Link.bind_ok h
  unfold splitOf at h1
  obtain ⟨⟨A, cfg'⟩, hs, h1⟩ := Link.bind_ok h1
  obtain ⟨objs', ha, h1⟩ := Link.bind_ok h1
  cases h1
  unfold selOf at hs
  cases hm : checks p with
  | false => simp [hm] at hs; cases hs
  | true =>
    simp only [hm, Bool.true_eq_false, ↓reduceIte] at hs
    obtain ⟨fp, hl, hs⟩ := Link.bind_ok hs
    rw [Lin.linearizeTab_hoist] at hs
    obtain ⟨A', hA, hs⟩ := Link.bind_ok hs
    cases hbud : B.budgetOk (B.prep (Lin.linearize fp p.memBytes)) with
    | false => simp [hbud] at hs; cases hs
    | true =>
      simp only [hbud, Bool.true_eq_false, ↓reduceIte, pure, Except.pure] at hs
      cases hs
      exact ⟨fp, A, objs, img, rfl, hl, hA, hbud, ha, hk, hw⟩

end Compile

/-- The compiler with options `o` and the functions split over `n` objects by `grp`. It compiles
the program that `compileRun o p t` compiles, splits, links and writes. -/
def compileSplit (o : Compile.Options) (n : Nat) (grp : Nat → Nat) (p : Program) (t : Target) :
    Except String ByteArray :=
  match Backend.of? t o with
  | none => .error ("compile: unsupported target " ++ t.name)
  | some B => do
    let (_, c) ← compileRun o p t
    let bs ← Compile.splitBytesOf B (c.optimize t.κ t.φ p) n grp
    pure ⟨bs.toArray⟩

/-- `compileSplit` is sound for every lawful backend and every split. -/
theorem compileSplit_sound_of_backend (o : Compile.Options) (B : Backend) (hB : B.Laws)
    (hreg : Backend.of? B.target o = some B) (n : Nat) (grp : Nat → Nat) :
    CompileSound.Statement (compileSplit o n grp) B.target := by
  intro p b hc hs
  unfold compileSplit at hc
  rw [hreg] at hc
  obtain ⟨⟨bs0, c⟩, -, hc⟩ := Link.bind_ok hc
  obtain ⟨bs, h, hb⟩ := Link.bind_ok hc
  cases hb
  obtain ⟨fp, A, objs, img, hm, hl, hA, hbud, ho, hk, hw⟩ := Compile.splitBytesOf_spec h
  exact Compile.sound_of_objects hB (c.optimize_sim B.target.κ B.target.φ p) hs hm hl hA hbud
    (Asm.objectsOf_assembleSplit ho) hk hw

/-- A split whose groups follow the order of the functions gives the executable of the whole
program, for a backend whose assembler has laws, whose `.text` alignment divides every
instruction's size and the page size, and whose pages hold at least 16 bytes: when
`compileWith o` and `compileSplit o n grp` both compile a program, they give the same bytes. -/
theorem compileSplit_same_of_backend {o : Compile.Options} {B : Backend} (hl : B.asm.Laws)
    (hsz : ∀ i, B.asm.align ∣ B.arch.size i)
    (hpg : ∀ P, B.asm.align ∣ 2 ^ (B.linkConfig P).pageBits)
    (h16 : ∀ P, 16 ∣ 2 ^ (B.linkConfig P).pageBits) {n : Nat} {grp : Nat → Nat}
    (hm : ∀ i, grp i ≤ grp (i + 1)) {p : Program} {t : Target} {b b' : ByteArray}
    (hB : Backend.of? t o = some B) (hc : compileWith o p t = .ok b)
    (hs : compileSplit o n grp p t = .ok b') : b = b' := by
  unfold compileWith at hc
  cases hr : compileRun o p t with
  | error => rw [hr] at hc; cases hc
  | ok r =>
    obtain ⟨bw, c⟩ := r
    rw [hr] at hc; cases hc
    unfold compileSplit at hs
    rw [hB] at hs
    obtain ⟨⟨bs0, c'⟩, hr', hs⟩ := Link.bind_ok hs
    rw [hr] at hr'; cases hr'
    obtain ⟨bs, h, hb⟩ := Link.bind_ok hs
    cases hb
    have hw := Compile.compileRun_bytesOf hB hr
    obtain ⟨fp, A, obj, img, -, hl1, hA, -, ho, hk, hw1⟩ := Compile.bytesOf_spec hw
    obtain ⟨fp', A', objs, img', -, hl2, hA', -, hos, hk', hw2⟩ := Compile.splitBytesOf_spec h
    rw [hl1] at hl2; cases hl2
    rw [hA] at hA'; cases hA'
    have := Asm.link_split_same hl hsz hm hos ho (hpg _) (h16 _) hk hk'
    subst this
    rw [hw1] at hw2
    cases hw2
    simp

/-- A split whose groups follow the order of the functions gives the executable of the whole
program, on every target, for every setting of the options: when `compileWith o` and
`compileSplit o n grp` both compile a program, they give the same bytes. -/
theorem compileSplit_same (o : Compile.Options) {n : Nat} {grp : Nat → Nat}
    (hm : ∀ i, grp i ≤ grp (i + 1)) (p : Program) (t : Target) (b b' : ByteArray)
    (hc : compileWith o p t = .ok b) (hs : compileSplit o n grp p t = .ok b') : b = b' := by
  cases hB : Backend.of? t o with
  | none =>
    simp [compileWith, compileRun, Compile.back, hB] at hc
    cases hc
  | some B =>
    have hmem : B ∈ backends o := List.mem_of_find?_eq_some hB
    simp only [backends, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact compileSplit_same_of_backend X64.asmLaws (fun _ => Nat.one_dvd _)
        (fun _ => Nat.one_dvd _) (fun _ => (by decide : 16 ∣ 2 ^ 12)) hm hB hc hs
    · exact compileSplit_same_of_backend A64.asm_laws (fun _ => Nat.dvd_refl 4)
        (fun _ => (by decide : 4 ∣ 2 ^ 16)) (fun _ => (by decide : 16 ∣ 2 ^ 16)) hm hB hc hs
    · exact compileSplit_same_of_backend X64.asmLaws (fun _ => Nat.one_dvd _)
        (fun _ => Nat.one_dvd _) (fun _ => (by decide : 16 ∣ 2 ^ 12)) hm hB hc hs
    · exact compileSplit_same_of_backend A64.asm_laws (fun _ => Nat.dvd_refl 4)
        (fun _ => (by decide : 4 ∣ 2 ^ 14)) (fun _ => (by decide : 16 ∣ 2 ^ 14)) hm hB hc hs

/-- A program split over objects in any way compiles to an executable with every property that
`compile_sound` states, on x64 Linux and on arm64 Linux, for every setting of the options. -/
theorem compileSplit_sound (o : Compile.Options) (n : Nat) (grp : Nat → Nat) :
    CompileSound.Statement (compileSplit o n grp) x64Linux ∧
      CompileSound.Statement (compileSplit o n grp) arm64Linux :=
  ⟨compileSplit_sound_of_backend o (x64Backend o) (x64Backend_laws o) rfl n grp,
    compileSplit_sound_of_backend o (a64Backend o) (a64Backend_laws o) rfl n grp⟩

end Millipede
