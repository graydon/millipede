# Attic

The files under this directory are not built: no `lean_lib` of `lakefile.toml` imports them and
no script runs them. They hold the whole-program compiler, which compiled a program in one piece,
with its soundness proofs, its unit file format, its tests and its scripts, and they keep the
paths they had in the repository so that a rewrite of a module-mode statement can consult the
proof it replaces. A file that held both module and whole-program code appears here in full,
while the built copy at the same path keeps only the module part.

The attic also holds the module compiler that read the bodies of a module's imports (`ModSrc`,
`Mod.front`, the old `Mod.build` and its unit files), the stub form that compiled a closed copy of a
module with a stub for each import (`Mod.buildI`), the link proofs over those compiles (`LinkSrc`,
`SrcLink`, `SrcRefine`, the word-only route of `modules_sound_words` and `link_sound_entry`), the C
object path (`Mod.objectC`, Link/C/ and the C call proofs) and the tests and scripts of all of them.
The module compiler in the build is `Mod.build` of Millipede/Top/ModFrontL.lean, which knows each
import by its interface alone.

The targets other than x64 Linux are here too, with their proofs, tests and scripts: arm64, RV64 and Windows and macOS code generation, and the ISA models of Thumb, M68k, RV32 and i386. The 32-bit models are not planned to return. The arm64 backend returns when it is scheduled, with a selector under the standard calling convention.
