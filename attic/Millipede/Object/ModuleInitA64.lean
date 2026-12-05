module

public import Millipede.Object.ModuleInit
public import Millipede.Target.A64.SelectProof

@[expose] public section

/-!
# The start of an arm64 program linked from renamed objects

On arm64, the loader's start of an image linked from renamed objects of a selected program gives
the starting condition that the arm64 backend's theorems assume, and at the identity renaming
`A64.init_of_link` gives the start of the image of the whole program.
-/

namespace Millipede.Mod

open Sel (wa)

/-- On arm64, linking objects of a selected program renamed by `symRen` gives the starting condition
of the selected program under the linker's symbol assignment composed with `symRen`. -/
theorem a64_init {k c : Nat} {P : Lin.Prog} {A : Asm.Prog A64.arch} {D : Sel.Selector A64.arch}
    {symRen : String → String} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (hs : Sel.select D P = .ok A) (ha : Asm.ObjectsOf A64.asm (renP Asm.WSI.ren symRen A) objs)
    (hk : Link.link cfg objs = .ok img) (hpg : cfg.pageBits = 16)
    (htop : cfg.stackTop = Abi.a64LinuxStackTop) (hent : symRen (Sel.fnSym P.main) = cfg.entry)
    (hsz : cfg.stackSize = P.stackBytes (A64.frameModel.words k c)) :
    ∃ symTab lo N, A64.Init P A symTab lo N k c (img.init A64.linux) := by
  have st := Sel.link_start A64.asm_laws ha hk A64.linux hpg.symm htop.symm (by rw [hpg]; decide)
    (by rw [htop]; decide)
  obtain ⟨-, hml, _, hfk, -⟩ := Sel.select_spec hs
  have hpg' : A64.linux.pageBits = 16 := rfl
  refine ⟨_, _, _, ⟨st.world, st.wx, loaded_ren a64_renLaws st.loaded, st.region, ?_,
    fun f hf a h => ?_, st.top.symm, ?_, ?_, fun fn hfn x hx => ?_, hsz ▸ st.size, bssAt_ren st.bss,
    fun b hb D hD => st.below _ (List.mem_map_of_mem (f := fun b : String × Nat => (symRen b.1, b.2)) hb) D hD⟩⟩
  · obtain ⟨fn, hfn⟩ : ∃ fn, P.funs[P.main]? = some fn := ⟨_, List.getElem?_eq_getElem hml⟩
    obtain ⟨f, hf, hsf⟩ := hfk P.main fn hfn
    refine ⟨f, hf, st.entry (renFn Asm.WSI.ren symRen f) (List.mem_map_of_mem (List.mem_of_getElem? hf)) ?_⟩
    simp [renFn, hsf.name, hent]
  · have := Asm.link_fn_dvd A64.asm_laws (k := 4) (fun _ => Nat.dvd_refl 4) (Nat.dvd_refl 4)
      (by decide) (by decide) ha hk (renFn Asm.WSI.ren symRen f) (List.mem_map_of_mem hf) a h
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_mod]
    exact Nat.mod_eq_zero_of_dvd this
  · have := st.lo_page
    rw [hpg'] at this
    omega
  · rw [st.words, hpg']
    show 2 ^ 13 * _ % 2 = 0
    omega
  · have h1 := Lin.frameBytes_le (A64.frameModel.words k c) P P.main
    have h2 : P.frameBytes (A64.frameModel.words k c) P.main = A64.fsize (Sel.frameW k c fn.frame) := by
      simp [Lin.Prog.frameBytes, hfn, A64.frameModel, FrameModel.words]
    have h3 : P.stackBytes (A64.frameModel.words k c) = (Lin.needs (A64.frameModel.words k c) P.funs).getD P.main 0 :=
      rfl
    have := st.size
    have := (A64.fsize_eq (Sel.frameW k c fn.frame)).symm
    exact st.zero _ (by omega)

theorem a64_ren_id {I : Type} (si : Asm.WSI I) : Asm.WSI.ren id si = si := by
  cases si <;> (try rename_i r; cases r) <;> rfl

end Millipede.Mod

namespace Millipede

/-- The initial state of an image linked from objects of a selected arm64 program satisfies
`A64.Init`. Function symbols are 4-aligned because every instruction is 4 bytes, the bottom of
the stack region is 16-byte aligned, and its size is a multiple of 64 KiB, so its number of
words is even. -/
theorem A64.init_of_link {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} {objs : List Obj}
    {img : Image} {D : Sel.Selector arch} (hs : Sel.select D P = .ok A)
    (ha : Asm.ObjectsOf asm A objs) (hk : Link.link (Compile.linkConfigA64W k c P) objs = .ok img) :
    ∃ symTab lo N, Init P A symTab lo N k c (img.init linux) :=
  Mod.a64_init (symRen := id) hs (by rwa [Mod.renP_id (A := arch) fun si => Mod.a64_ren_id si]) hk rfl rfl rfl rfl

end Millipede
