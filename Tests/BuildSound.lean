module

public import Millipede.Top.BuildSound
public import Tests.ModBuild
public import Tests.ModSrcs
meta import Millipede.Top.BuildSound
meta import Tests.ModBuild
meta import Tests.ModSrcs
-- The kernel reads the bodies of the programs' functions to decide the checks on their sources.
import all Millipede.Top.Examples
import all Tests.Sep.A
import all Tests.Sep.B
import all Tests.ModBuild

@[expose] public section

/-!
# Soundness of module builds of two programs

`hello` built as one module by `Mod.buildOne` and the three modules of `mbProg` built by
`Mod.buildAll` and by `mpc --build` give bytes that are sound for the program. Each theorem
applies a headline of `Millipede/Top/BuildSound.lean` with every fact about the sources proved:
the program's safety theorem, `#mp_mod_srcs`'s proofs that the sources fit together and are
built, and checks that the kernel decides.
-/

namespace Millipede.Tests.BuildSound

open Millipede Millipede.Examples Millipede.Tests.ModBuild

/-- `hello` calls no function, so its calls agree with the empty table that `Mod.coreDefs`
collects. -/
theorem hello_coh : hello.Coh (Mod.coreDefs hello) := by
  have h : Mod.coreDefs hello = [] := (rfl)
  rw [h]; exact Program.coh_nil hello

/-- The bytes of `hello` built as one module for x64 Linux are sound for `hello`. -/
theorem hello_buildOne_sound {b : ByteArray} (h : Mod.buildOne {} hello x64Linux = .ok b) :
    SoundFor x64Linux hello b.data.toList :=
  Mod.buildOne_sound h hello.safe hello_coh

/-- The three module sources of `mbProg` fit together, the last holds the root program, the
program is safe and the exports `mix` and `blend` cross module boundaries as words. -/
theorem mbProg_sources : ProgramSources mbProg mbProg.modSrcs where
  resolved := mbProg.modSrcs_resolved
  rootLast := by decide
  safe := mbProg.safe
  words := Comp.X64.LinkWords.of_check mbProg.modSrcs_built (by decide)

/-- The bytes of `mbProg`'s three modules compiled by `Mod.buildAll` and linked by `Mod.link` are
sound for `mbProg`. -/
theorem mbProg_buildAll_sound {outs : List Mod.Out} {bs : List UInt8}
    (hb : Mod.buildAll {} mbProg.modSrcs = .ok outs) (hl : Mod.link (Mod.x64Tgt {}) outs = .ok bs) :
    SoundFor x64Linux mbProg bs :=
  Mod.buildAll_sound hb hl (by decide) mbProg_sources

/-- The units that `#mp_emit_mods` writes for `mbProg` are those of its module sources, since the
program calls no C function. -/
theorem mbProg_units : mbProg.modSrcs.map (fun m => { m with cImports := mbProg.cExts }) = mbProg.modSrcs :=
  (rfl)

/-- The bytes that `mpc --build` writes from the units that `#mp_emit_mods` wrote for `mbProg` are
sound for `mbProg`. -/
theorem mbProg_mpc_sound {o : Compile.Options} {us : List ModUnit} {outs : List Mod.Out}
    {bs : List UInt8} {prog : String × String} {thms : List String}
    (hu : ModUnit.ofAll {} (mbProg.modSrcs.map fun m => { m with cImports := mbProg.cExts }) prog thms =
      .ok us)
    (hb : ModUnit.buildAll o us = .ok outs) (hl : ModUnit.link o us outs = .ok (.image bs)) :
    SoundFor x64Linux mbProg bs :=
  ModUnit.buildAll_sound (mbProg_units ▸ hu) hb hl mbProg_sources

-- Both builds succeed, so the hypotheses of the theorems above are met. The kernel does not
-- evaluate them, because the link keys its hash maps by strings and the kernel cannot unfold
-- `String.hash`.
#guard (Mod.buildOne {} hello x64Linux).toBool
#guard (do Mod.link (Mod.x64Tgt {}) (← Mod.buildAll {} mbProg.modSrcs)).toBool

-- The checks refuse sources that break them: without its last module, `mbProg` has no module that
-- holds the root program, and `Tests.Sep.C` and `Httpd` export functions with a reference view.
#guard !(mbProg.modSrcs.dropLast.getLast?.bind (·.root)).isSome
#guard !(Sep.C.prog.modSrcs.all ModSrc.wordsOk)
#guard !(Httpd.httpd.modSrcs.all ModSrc.wordsOk)

end Millipede.Tests.BuildSound
