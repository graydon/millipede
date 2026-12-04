# Attic

The files under this directory are not built: no `lean_lib` of `lakefile.toml` imports them and
no script runs them. They hold the whole-program compiler, which compiled a program in one piece,
with its soundness proofs, its unit file format, its tests and its scripts, and they keep the
paths they had in the repository so that a rewrite of a module-mode statement can consult the
proof it replaces. A file that held both module and whole-program code appears here in full,
while the built copy at the same path keeps only the module part.
