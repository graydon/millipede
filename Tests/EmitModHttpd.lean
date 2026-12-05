module

public import Millipede.Meta.EmitMod
public import Millipede.Top.ModFrontL
public import Examples.Httpd.Main
meta import Millipede.Meta.EmitMod
meta import Millipede.Top.ModFrontL
meta import Examples.Httpd.Main

@[expose] public section

/-!
# The modules of the HTTP server, each compiled from the source that `#mp_emit_mod` declares

`#mp_emit_mod` declares the source of each Lean module of the server of Examples/Httpd, which
`Mod.build` then compiles in the order of their imports, each against the signatures that the
modules before it export. A module that the build refuses is reported with the refusal and left
out, so a module after it that imports it is refused for want of its signatures. The front of
each module, which reads no signature, gives that module's own refusal. The messages below are
the census of what the build of the server from interfaces accepts today.
-/

#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Bytes
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Text
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.InBuf
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.OutBuf
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Decimal
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Content
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.ReqLine
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Headers
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Response
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Server
#mp_emit_mod ".lake/test-emitmod/httpd-units" for Examples.Httpd.Main

namespace Millipede.Tests.EmitModHttpd

open Millipede

/-- The server's module sources in the order of their imports. -/
def srcs : List ModSrcI :=
  [Examples.Httpd.Bytes.modSrcI, Examples.Httpd.Text.modSrcI, Examples.Httpd.InBuf.modSrcI,
   Examples.Httpd.OutBuf.modSrcI, Examples.Httpd.Decimal.modSrcI, Examples.Httpd.Content.modSrcI,
   Examples.Httpd.ReqLine.modSrcI, Examples.Httpd.Headers.modSrcI, Examples.Httpd.Response.modSrcI,
   Examples.Httpd.Server.modSrcI, Examples.Httpd.Main.modSrcI]

/-- The sources that hold a function or a program. A module whose functions are all generic holds
none, because the modules that call its functions compile their instances. -/
def built : List ModSrcI := srcs.filter fun m => m.root.isSome || m.ownSigs.length != m.imports.length

/-- Each module built by `Mod.build` against the signatures of the modules before it that built,
with its refusal when it is refused. -/
def results : List (String × Except String (List Mod.Out)) :=
  (built.foldl (fun (outs, rs) m =>
    match Mod.build {} m (Mod.sigsOf outs) with
    | .ok os => (outs ++ os, rs ++ [(m.name, .ok os)])
    | .error e => (outs, rs ++ [(m.name, .error e)])) (([] : List Mod.Out), [])).2

/-- The functions of each module's unit before the backend, for a module whose front succeeds.
The front reads no signature of another module, so it shows each module's own refusal even when a
module before it is refused. -/
def unitFns : List (String × Except String (List String)) := built.map fun m =>
  (m.name, (m.parts.mapM (Mod.front {})).map fun ss => ss.flatMap fun (s : Mod.Src) =>
    s.fns.map fun (f : Flat.Tab.Fn) => f.name)

-- The sizes of each source: its exports, its imports and its reference views.
/-- info: [("Examples.Httpd.Bytes", 4, 0, 0), ("Examples.Httpd.Text", 0, 0, 0), ("Examples.Httpd.InBuf", 0, 0, 0),
  ("Examples.Httpd.OutBuf", 0, 0, 0), ("Examples.Httpd.Decimal", 1, 0, 0), ("Examples.Httpd.Content", 26, 0, 0),
  ("Examples.Httpd.ReqLine", 5, 0, 0), ("Examples.Httpd.Headers", 6, 0, 0), ("Examples.Httpd.Response", 6, 25, 106),
  ("Examples.Httpd.Server", 11, 22, 39), ("Examples.Httpd.Main", 0, 2, 0)] -/
#guard_msgs (whitespace := lax) in
#eval srcs.map fun m => (m.name, m.exports.length, m.imports.length, m.refs.length)

-- Each module that holds a function or the program, built in order: its output's export and
-- import counts, or the refusal.
/-- info: ["Examples.Httpd.Bytes: ok, 4 parts", "Examples.Httpd.Decimal: ok, 1 parts", "Examples.Httpd.Content: ok, 26 parts",
  "Examples.Httpd.ReqLine: ok, 5 parts", "Examples.Httpd.Headers: ok, 6 parts",
  "Examples.Httpd.Response: module Examples.Httpd.Response.Httpd.OutBuf.putDec$512: function Examples.Httpd.Response.Httpd.OutBuf.putDec$512 is outside the lowered fragment: a `&mut` slice view passed to a function by its signature",
  "Examples.Httpd.Server: module Httpd.apply: the signature of import Httpd.bodyLen records another convention or more stack than its interface",
  "Examples.Httpd.Main: module Examples.Httpd.Main: the signature of import Httpd.initR records another convention or more stack than its interface"] -/
#guard_msgs (whitespace := lax) in
#eval results.map fun (n, r) => match r with
  | .ok os => s!"{n}: ok, {os.length} parts"
  | .error e => s!"{n}: {e}"

-- Each module's front on its own: the number of functions of its unit, or its refusal.
/-- info: ["Examples.Httpd.Bytes: front ok, 4 functions", "Examples.Httpd.Decimal: front ok, 1 functions",
  "Examples.Httpd.Content: front ok, 26 functions", "Examples.Httpd.ReqLine: front ok, 5 functions",
  "Examples.Httpd.Headers: front ok, 6 functions",
  "Examples.Httpd.Response: module Examples.Httpd.Response.Httpd.OutBuf.putDec$512: function Examples.Httpd.Response.Httpd.OutBuf.putDec$512 is outside the lowered fragment: a `&mut` slice view passed to a function by its signature",
  "Examples.Httpd.Server: front ok, 45 functions", "Examples.Httpd.Main: front ok, 0 functions"] -/
#guard_msgs (whitespace := lax) in
#eval unitFns.map fun (n, r) => match r with
  | .ok fns => s!"{n}: front ok, {fns.length} functions"
  | .error e => s!"{n}: {e}"

-- The number of function names that the units of two modules both define, which are the
-- instances of generic functions that both compile.
/-- info: 0 -/
#guard_msgs (whitespace := lax) in
#eval (unitFns.filterMap fun (n, r) => r.toOption.map (n, ·)) |> fun us =>
  ((us.flatMap fun (n, fns) => fns.map (n, ·)).filter fun (n, f) =>
    us.any fun (n', fns') => n' < n && fns'.contains f).map (·.2) |>.eraseDups |>.length

end Millipede.Tests.EmitModHttpd
