## Common rules

- **Read first:** `AGENTS.md`, `doc/agents/DESIGN.md` and `doc/agents/DECISIONS.md` (normative), `doc/agents/STYLE.md` and `doc/agents/WORKING.md` (binding; note STYLE item 12 and WORKING's paragraph on timing declarations), `doc/REFERENCE.md`, and `doc/decisions.md` plus the `doc/decisions/` files for your area.
- **Setup:** to get a build in seconds, copy the main checkout's build: `cp -a /workspaces/millipede/.lake <your worktree>/`.
- **Proof rules:** no sorry, axiom, native_decide or bv_decide. Never weaken a theorem.
- **Modularity:** strictly module-at-a-time; no whole-program operations.
- **Commits:** commit green states as you go, with `git commit --no-gpg-sign`. Commit as a command on its own, not chained. Never skip hooks.
- **Hands off:** `doc/agents/STYLE.md`, `doc/agents/WORKING.md`, `scripts/lib/meta-files.txt` (tell me if you add a Meta file), and the top-level `README.md` and `NEWS`.
- **Other agents running now, each owning its files:**
  - **W3** owns `Millipede/Examples/Wg/Wg*`, `scripts/examples/wg/`, and the `recvmmsg`/`sendmmsg` additions to `Lib/Sys.lean` and `sys.c`.
  - **O2** owns the ChaCha20, Poly1305, AEAD and CtA examples, plus small code-generation fixes for them.
  - **LIT** owns string literals in the elaborator.
  - **INT** owns signed and 32-bit types.
  - **B1** owns build time, `lakefile.lean` and the module graph.
  - **CG1** owns x86-64 selection quality: `Target/X64/Kit.lean`'s patterns and `SelOk*.lean`, `Backend/DeadStore.lean`, and constant-index folding in `Compile/Lower.lean`'s `resolvePlace`.

  Do not edit another agent's files. Merge main often (`git merge main`), at least before each big step and before reporting, so conflicts stay small.
- **Time:** the owner's subscription ends in about 8 hours. Commit a green, mergeable state early and often. If time runs short, report what is done and what is not, rather than leaving work half-built.
- **Before reporting,** merge main and run the gate:
  - build all six targets (`lake build Millipede Millipede.Tests MillipedeLib Millipede.Examples Millipede.Tests.Programs MillipedeMulti`);
  - `scripts/quick.sh`, `scripts/test-multimodule.sh`, `scripts/test-examples.sh`;
  - `scripts/audit.sh`, `bash scripts/test-meta-audit.sh`;
  - `scripts/test-generated.sh`. Read its diff, and use `--update` only for your own changes.
- **Report,** under a page:
  - the branch and last commit;
  - the gate results;
  - what changed and what is proved;
  - the `scripts/loc.sh` library delta;
  - the elaboration time of each changed module;
  - what turned out false;
  - candidate STYLE/WORKING rules with evidence.
