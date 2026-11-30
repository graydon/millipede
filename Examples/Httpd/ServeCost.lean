module

public import Examples.Httpd.Server
public import Millipede.Target.X64.Select
-- The bounds read the bodies of the functions they bound and of their callees.
import all Examples.Httpd.Server
import all Examples.Httpd.Response
import all Examples.Httpd.Content
import all Examples.Httpd.Decimal
import all Examples.Httpd.OutBuf
import all Examples.Httpd.InBuf
import all Examples.Httpd.ReqLine

@[expose] public section

/-!
# The static costs of the server's writes, reads and answers

A reactor step of the server calls `writeOut`, `writeLog`, `readMore`, `serveDec` and, through
`classify`, `findEnd`, `Dec.refuse` and `Dec.more`. This module bounds each run of each of them
by its static cost under `X64.costModel`, a number computed here once, so that the step bound of
Examples/Httpd/StepCost.lean charges each call that number without reading the callee's term.
None of these functions reads the bytes of a request, so an edit of the parsers of
Examples/Httpd/Bytes.lean leaves this module as it is.
-/

namespace Httpd

open Millipede

set_option maxRecDepth 100000

theorem writeOut.steps_x64 (oracle : Oracle) :
    ∀ env w, (writeOut.exp.exec oracle .nil X64.costModel .nil .split env w).steps ≤ 848 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

theorem writeLog.steps_x64 (oracle : Oracle) :
    ∀ env w, (writeLog.exp.exec oracle .nil X64.costModel .nil .split env w).steps ≤ 970 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

theorem readMore.steps_x64 (oracle : Oracle) :
    ∀ env w, (readMore.exp.exec oracle .nil X64.costModel .nil .split env w).steps ≤ 470188 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

theorem serveDec.steps_x64 (oracle : Oracle) :
    ∀ env w, (serveDec.exp.exec oracle .nil X64.costModel .nil .split env w).steps ≤ 349542 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

theorem findEnd.steps_x64 (oracle : Oracle) :
    ∀ env w, ((findEnd.exp 1024 (by decide)).exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 1825997 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

theorem Dec.refuse.steps_x64 (oracle : Oracle) :
    ∀ env w, (Dec.refuse.exp.exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 320 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

theorem Dec.more.steps_x64 (oracle : Oracle) :
    ∀ env w, (Dec.more.exp.exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 370 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by decide +kernel)

end Httpd
