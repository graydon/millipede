module

public import Millipede.Target.X64.ReactorRun
public import Millipede.Link.CHeadline

/-!
# The headline theorem of x86-64 Linux for programs that call C

`link_cfacts` proves what the composition needs of the entries of C functions that x86-64 places in
its machine: placing them changes only the machine's list of entries, the machine finds an entry by
its address, and its call of an entry is Core's extern call by `Compose.x64_ccall`.
`Compose.x64_cheadline` is then `Compose.link_cheadline` for `X64.link`.
-/

@[expose] public section

namespace Millipede.X64

/-- The machine finds the entry at an address below `2^64` among its entries by that address. -/
theorem cEntryAt_withC {env : MachEnv} {entries : List CEntry} {addr : Nat}
    (below : addr < 2 ^ 64) :
    cEntryAt (withC env entries) addr = entries.find? (·.addr == addr) := by
  simp [cEntryAt, withC, Nat.mod_eq_of_lt below]

/-- **What x86-64 proves of the entries of C functions in its machine.** -/
theorem link_cfacts : link.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable _ _ _ _ := rfl
  stepEvents _ _ _ _ _ stepped := step_events stepped
  noC _ _ entries addr below absent := by
    show (cEntryAt _ addr).map _ = none
    rw [cEntryAt_withC below, List.find?_eq_none.mpr fun entry member same =>
      absent entry member (by simpa using same)]
    rfl
  made oracle loaded entries entry member unique below sym sig ofSig := by
    have found : cEntryAt (withC (machEnv oracle loaded) entries) entry.addr = some entry := by
      rw [cEntryAt_withC below]
      cases found : entries.find? (·.addr == entry.addr) with
      | none =>
        exact absurd (List.find?_eq_none.mp found entry member) (by simp)
      | some other =>
        have same := unique other (List.mem_of_find?_eq_some found)
          (by simpa using List.find?_some found)
        rw [same]
    exact ⟨⟨entry, found, ofSig⟩, _, by show (cEntryAt _ _).map _ = _; rw [found]; rfl⟩
  ccall := Link.Compose.x64_ccall

end Millipede.X64

namespace Millipede.Link

/-- **The headline theorem of x86-64 Linux for programs that call C**, from the claims of the
passes: it is `Compose.link_cheadline` for `X64.link`, whose machine `reactorSim` proves simulates
the source reactor and whose entries of C functions `X64.link_cfacts` proves what it needs of. -/
theorem Compose.x64_cheadline (claims : PassClaims X64.link) : Headline.CStatement X64.link :=
  Compose.link_cheadline X64.link_facts X64.link_cfacts claims
    (reactorSim X64.link_facts X64.reactorRun)

end Millipede.Link
