module

public import Millipede.Object.ModuleAsm
public import Millipede.Target.X64.SelectCall
public import Millipede.Target.A64.SelectProof
public import Millipede.Target.SelInit

@[expose] public section

/-!
# The start of a program linked from renamed objects

The objects of the modules are objects of the selected program the modules make together, renamed
into the names of the linked program. The loader's start of the linked image then gives the
starting condition that the backend's theorems assume for the selected program itself, under the
linker's symbol assignment composed with the renaming, when the renaming gives the entry function
the linker's entry name and the linker reserves the program's stack bound. At the identity
renaming and the backend's link configuration, `X64.init_of_link` and `A64.init_of_link` give the
start of the image of the whole program.
-/

namespace Millipede.Mod

open Sel (wa)

/-- On x64, linking objects of a selected program renamed by `ρ` gives the starting condition of
the selected program under the linker's symbol assignment composed with `ρ`. -/
theorem x64_init {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog X64.arch}
    {ρ : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (hs : X64.select k c P mb = .ok A) (ha : Asm.ObjectsOf X64.asm (renP X64.SI.ren ρ A) objs)
    (hk : Link.link cfg objs = .ok img) (hpg : cfg.pageBits = 12)
    (htop : cfg.stackTop = 0x7ffffffff000) (hent : ρ (Sel.fnSym P.main) = cfg.entry)
    (hsz : cfg.stackSize = P.stackBytes (X64.φ.words k c)) :
    ∃ σ lo N, X64.Init k c P A σ lo N (img.init X64.linux) := by
  have st := Sel.link_start X64.asmLaws ha hk X64.linux hpg.symm htop.symm (by rw [hpg]; decide)
    (by rw [htop]; decide)
  obtain ⟨hmain, hml, _, hfk, -⟩ := Sel.select_spec (X64.select_ok hs)
  refine ⟨_, _, _, ⟨st.world, st.wx, loaded_ren x64_renLaws st.loaded, st.region, ?_, ?_,
    fun fn hfn x hx => ?_, hsz ▸ st.size, bssAt_ren st.bss, fun b hb D hD => ?_, fun r hr => ?_⟩⟩
  · obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
    refine ⟨f, hf, st.entry (renFn X64.SI.ren ρ f) (List.mem_map_of_mem (List.mem_of_getElem? hf)) ?_⟩
    simp [renFn, hsf.name, hent]
  · exact st.top.symm
  · have hroom : Sel.frameW k c fn.frame + 1 ≤ Sel.stackWords cfg := by
      have h1 := Lin.frameBytes_le (X64.φ.words k c) P P.main
      rw [X64.frameBytes_eq hfn] at h1
      have h2 : P.stackBytes (X64.φ.words k c) = (Lin.needs (X64.φ.words k c) P.funs).getD P.main 0 :=
        rfl
      have := st.size
      omega
    rw [X64.load_wa st.region (by omega), st.zero _ (by omega)]
  · exact st.below _ (List.mem_map_of_mem (f := fun b : String × Nat => (ρ b.1, b.2)) hb) D hD
  · simp only [Image.init, X64.linux]
    exact ite_eq_right_iff.2 fun h => absurd h hr

/-- On arm64, linking objects of a selected program renamed by `ρ` gives the starting condition of
the selected program under the linker's symbol assignment composed with `ρ`. -/
theorem a64_init {k c : Nat} {P : Lin.Prog} {A : Asm.Prog A64.arch} {D : Sel.Selector A64.arch}
    {ρ : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (hs : Sel.select D P = .ok A) (ha : Asm.ObjectsOf A64.asm (renP Asm.WSI.ren ρ A) objs)
    (hk : Link.link cfg objs = .ok img) (hpg : cfg.pageBits = 16)
    (htop : cfg.stackTop = Abi.a64LinuxStackTop) (hent : ρ (Sel.fnSym P.main) = cfg.entry)
    (hsz : cfg.stackSize = P.stackBytes (A64.φ.words k c)) :
    ∃ σ lo N, A64.Init P A σ lo N k c (img.init A64.linux) := by
  have st := Sel.link_start A64.asm_laws ha hk A64.linux hpg.symm htop.symm (by rw [hpg]; decide)
    (by rw [htop]; decide)
  obtain ⟨-, hml, _, hfk, -⟩ := Sel.select_spec hs
  have hpg' : A64.linux.pageBits = 16 := rfl
  refine ⟨_, _, _, ⟨st.world, st.wx, loaded_ren a64_renLaws st.loaded, st.region, ?_,
    fun f hf a h => ?_, st.top.symm, ?_, ?_, fun fn hfn x hx => ?_, hsz ▸ st.size, bssAt_ren st.bss,
    fun b hb D hD => st.below _ (List.mem_map_of_mem (f := fun b : String × Nat => (ρ b.1, b.2)) hb) D hD⟩⟩
  · obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
    refine ⟨f, hf, st.entry (renFn Asm.WSI.ren ρ f) (List.mem_map_of_mem (List.mem_of_getElem? hf)) ?_⟩
    simp [renFn, hsf.name, hent]
  · have := Asm.link_fn_dvd A64.asm_laws (k := 4) (fun _ => Nat.dvd_refl 4) (Nat.dvd_refl 4)
      (by decide) (by decide) ha hk (renFn Asm.WSI.ren ρ f) (List.mem_map_of_mem hf) a h
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_mod]
    exact Nat.mod_eq_zero_of_dvd this
  · have := st.lo_page
    rw [hpg'] at this
    omega
  · rw [st.words, hpg']
    show 2 ^ 13 * _ % 2 = 0
    omega
  · have h1 := Lin.frameBytes_le (A64.φ.words k c) P P.main
    have h2 : P.frameBytes (A64.φ.words k c) P.main = A64.fsize (Sel.frameW k c fn.frame) := by
      simp [Lin.Prog.frameBytes, hfn, A64.φ, FrameModel.words]
    have h3 : P.stackBytes (A64.φ.words k c) = (Lin.needs (A64.φ.words k c) P.funs).getD P.main 0 :=
      rfl
    have := st.size
    have := (A64.fsize_eq (Sel.frameW k c fn.frame)).symm
    exact st.zero _ (by omega)

/-- Renaming by the identity leaves a program unchanged when it leaves every instruction
unchanged. -/
theorem renP_id {A : Asm.Arch} {ren : (String → String) → A.SInstr → A.SInstr}
    (h : ∀ si, ren id si = si) (P : Asm.Prog A) : renP ren id P = P := by
  have h' : ren id = id := funext h
  have hf : renFn ren id = id := funext fun _ => by simp [renFn, h']
  simp [renP, hf]

theorem x64_ren_id (si : X64.SI) : X64.SI.ren id si = si := by
  cases si <;> (try rename_i r; cases r) <;> rfl

theorem a64_ren_id {I : Type} (si : Asm.WSI I) : Asm.WSI.ren id si = si := by
  cases si <;> (try rename_i r; cases r) <;> rfl

end Millipede.Mod

namespace Millipede

/-- The initial state of an image linked from objects of a selected x64 program satisfies `Init`
for the Lin program, the Asm program and the linker's symbol map, with the stack region formed by
the image's stack pages. -/
theorem X64.init_of_link {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    {objs : List Obj} {img : Image} (hs : select k c P mb = .ok A) (ha : Asm.ObjectsOf asm A objs)
    (hk : Link.link (Compile.linkConfigW k c P) objs = .ok img) :
    ∃ σ lo N, Init k c P A σ lo N (img.init linux) :=
  Mod.x64_init (ρ := id) hs (by rwa [Mod.renP_id Mod.x64_ren_id]) hk rfl rfl rfl rfl

/-- The initial state of an image linked from objects of a selected arm64 program satisfies
`A64.Init`. Function symbols are 4-aligned because every instruction is 4 bytes, the bottom of
the stack region is 16-byte aligned, and its size is a multiple of 64 KiB, so its number of
words is even. -/
theorem A64.init_of_link {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} {objs : List Obj}
    {img : Image} {D : Sel.Selector arch} (hs : Sel.select D P = .ok A)
    (ha : Asm.ObjectsOf asm A objs) (hk : Link.link (Compile.linkConfigA64W k c P) objs = .ok img) :
    ∃ σ lo N, Init P A σ lo N k c (img.init linux) :=
  Mod.a64_init (ρ := id) hs (by rwa [Mod.renP_id (A := arch) fun si => Mod.a64_ren_id si]) hk rfl rfl rfl rfl

end Millipede
