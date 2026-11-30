module

public import Millipede.Object.ModuleAsm
public import Millipede.Target.X64.SelectCall
public import Millipede.Target.SelInit

@[expose] public section

/-!
# The start of a program linked from renamed objects

The objects of the modules are objects of the selected program the modules make together, renamed
into the names of the linked program. The loader's start of the linked image then gives the
starting condition that the backend's theorems assume for the selected program itself, under the
linker's symbol assignment composed with the renaming, when the renaming gives the entry function
the linker's entry name and the linker reserves the program's stack bound. At the identity
renaming and the backend's link configuration, `X64.init_of_link` gives the start of the image of
the whole program.
-/

namespace Millipede.Mod

open Sel (wa)

/-- On x64, linking objects of a selected program renamed by `symRen` gives the starting condition
of the selected program under the linker's symbol assignment composed with `symRen`. -/
theorem x64_init {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog X64.arch}
    {symRen : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (hs : X64.select k c P mb = .ok A) (ha : Asm.ObjectsOf X64.asm (renP X64.SI.ren symRen A) objs)
    (hk : Link.link cfg objs = .ok img) (hpg : cfg.pageBits = 12)
    (htop : cfg.stackTop = 0x7ffffffff000) (hent : symRen (Sel.fnSym P.main) = cfg.entry)
    (hsz : cfg.stackSize = P.stackBytes (X64.frameModel.words k c)) :
    ∃ symTab lo N, X64.Init k c P A symTab lo N (img.init X64.linux) := by
  have st := Sel.link_start X64.asmLaws ha hk X64.linux hpg.symm htop.symm (by rw [hpg]; decide)
    (by rw [htop]; decide)
  obtain ⟨hmain, hml, _, hfk, -⟩ := Sel.select_spec (X64.select_ok hs)
  refine ⟨_, _, _, ⟨st.world, st.wx, loaded_ren x64_renLaws st.loaded, st.region, ?_, ?_,
    fun fn hfn x hx => ?_, hsz ▸ st.size, bssAt_ren st.bss, fun b hb D hD => ?_, fun r hr => ?_⟩⟩
  · obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
    refine ⟨f, hf, st.entry (renFn X64.SI.ren symRen f) (List.mem_map_of_mem (List.mem_of_getElem? hf)) ?_⟩
    simp [renFn, hsf.name, hent]
  · exact st.top.symm
  · have hroom : Sel.frameW k c fn.frame + 1 ≤ Sel.stackWords cfg := by
      have h1 := Lin.frameBytes_le (X64.frameModel.words k c) P P.main
      rw [X64.frameBytes_eq hfn] at h1
      have h2 : P.stackBytes (X64.frameModel.words k c) = (Lin.needs (X64.frameModel.words k c) P.funs).getD P.main 0 :=
        rfl
      have := st.size
      omega
    rw [X64.load_wa st.region (by omega), st.zero _ (by omega)]
  · exact st.below _ (List.mem_map_of_mem (f := fun b : String × Nat => (symRen b.1, b.2)) hb) D hD
  · simp only [Image.init, X64.linux]
    exact ite_eq_right_iff.2 fun h => absurd h hr

/-- Renaming by the identity leaves a program unchanged when it leaves every instruction
unchanged. -/
theorem renP_id {A : Asm.Arch} {ren : (String → String) → A.SInstr → A.SInstr}
    (h : ∀ si, ren id si = si) (P : Asm.Prog A) : renP ren id P = P := by
  have h' : ren id = id := funext h
  have hf : renFn ren id = id := funext fun _ => by simp [renFn, h']
  simp [renP, hf]

theorem x64_ren_id (si : X64.SI) : X64.SI.ren id si = si := by
  cases si <;> (try rename_i r; cases r) <;> rfl

end Millipede.Mod

namespace Millipede

/-- The initial state of an image linked from objects of a selected x64 program satisfies `Init`
for the Lin program, the Asm program and the linker's symbol map, with the stack region formed by
the image's stack pages. -/
theorem X64.init_of_link {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    {objs : List Obj} {img : Image} (hs : select k c P mb = .ok A) (ha : Asm.ObjectsOf asm A objs)
    (hk : Link.link (Compile.linkConfigW k c P) objs = .ok img) :
    ∃ symTab lo N, Init k c P A symTab lo N (img.init linux) :=
  Mod.x64_init (symRen := id) hs (by rwa [Mod.renP_id Mod.x64_ren_id]) hk rfl rfl rfl rfl

end Millipede
