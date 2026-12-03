module

public import Millipede.Object.FnDistinct

@[expose] public section

/-!
# The x64 start of a linked image

`Mod.x64_init` gives the starting condition `X64.Init` of a selected x64 program from the start of
the image linked from its renamed objects, when the renamed names of the program's own functions
are distinct. The linker places own functions with code at distinct addresses (`x64_fn_addr_ne`),
which is `Init`'s `distinct` field. At the identity renaming and the backend's link configuration,
`X64.init_of_link` gives the start of the image of the whole program, whose own names are distinct
by `ownNames_nodup`.
-/

namespace Millipede.Mod

open Sel (wa)

/-- On x64, linking objects of a selected program renamed by `symRen` gives the starting condition
of the selected program under the linker's symbol assignment composed with `symRen`, when the
renamed names of the program's own functions are distinct. -/
theorem x64_init {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog X64.arch}
    {symRen : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (hs : X64.select k c P mb = .ok A) (ha : Asm.ObjectsOf X64.asm (renP X64.SI.ren symRen A) objs)
    (hk : Link.link cfg objs = .ok img) (hpg : cfg.pageBits = 12)
    (htop : cfg.stackTop = 0x7ffffffff000) (hent : symRen (Sel.fnSym P.main) = cfg.entry)
    (hsz : cfg.stackSize = P.stackBytes (X64.frameModel.words k c))
    (hnd : ((A.funs.take P.funs.length).map fun f => symRen f.name).Nodup) :
    ∃ symTab lo N, X64.Init k c P A symTab lo N (img.init X64.linux) := by
  have st := Sel.link_start X64.asmLaws ha hk X64.linux hpg.symm htop.symm (by rw [hpg]; decide)
    (by rw [htop]; decide)
  obtain ⟨hmain, hml, _, hfk, -⟩ := Sel.select_spec (X64.select_ok hs)
  refine ⟨_, _, _, ⟨st.world, st.wx, loaded_ren x64_renLaws st.loaded, st.region, ?_, ?_,
    fun fn hfn x hx hxa => ?_, hsz ▸ st.size, fun r hr => ?_,
    fun i j f g a b hi hj hij hf hg hfs hgs hfa hgb =>
      x64_fn_addr_ne hs ha hk hpg htop hent hsz hnd hij hi hj hf hg hfs hgs hfa hgb⟩⟩
  · obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
    refine ⟨f, hf, st.entry (renFn X64.SI.ren symRen f) (List.mem_map_of_mem (List.mem_of_getElem? hf)) ?_⟩
    simp [renFn, hsf.name, hent]
  · exact st.top.symm
  · -- the frame of `main` holds its slot words and fits in the stack region
    rcases X64.abiW_cases k c fn with ⟨h0, -⟩ | ⟨hlo, hhi⟩
    · omega
    have hroom : X64.abiW k c fn ≤ Sel.stackWords cfg := by
      have h1 := Lin.frameBytes_le (X64.frameModel.words k c) P P.main
      rw [X64.frameBytes_eq hfn] at h1
      have h2 : P.stackBytes (X64.frameModel.words k c) = (Lin.needs (X64.frameModel.words k c) P.funs).getD P.main 0 :=
        rfl
      have := st.size
      omega
    rw [X64.load_wa st.region (by omega), st.zero _ (by omega)]
  · simp only [Image.init, X64.linux]
    exact ite_eq_right_iff.2 fun h => absurd h hr

end Millipede.Mod

namespace Millipede

/-- The initial state of an image linked from objects of a selected x64 program satisfies `Init`
for the Lin program, the Asm program and the linker's symbol map, with the stack region formed by
the image's stack pages. -/
theorem X64.init_of_link {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    {objs : List Obj} {img : Image} (hs : select k c P mb = .ok A)
    (ha : Asm.ObjectsOf asm A objs) (hk : Link.link (Compile.linkConfigW k c P) objs = .ok img) :
    ∃ symTab lo N, Init k c P A symTab lo N (img.init linux) :=
  Mod.x64_init (symRen := id) hs (by rwa [Mod.renP_id Mod.x64_ren_id]) hk rfl rfl rfl rfl
    (Mod.ownNames_nodup hs)

end Millipede
