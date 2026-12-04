import Millipede

/-! The Lean half of `scripts/check/unit-check.sh`. In the directory that `MP_UNIT_CHECK` names it writes
`units/NAME.mpu`, the unit file of every program of `Examples.registry` made by the frontend, and
`refs/NAME.TARGET`, the image that `compileWith` gives in process under the entry's options
(`Entry.options`) for every target. For the self-test it writes `seeded/exit42.mpu`, the unit of
`exit42` with every immediate 42 of its Flat programs replaced by 43, in the main statement and in
every function. -/

open Millipede

/-- The statement with every immediate operand `a` of a move or an extern call replaced by `b`. -/
def swapImm (a b : UInt64) : Flat.Tab.Stmt → Flat.Tab.Stmt
  | .seq x y => .seq (swapImm a b x) (swapImm a b y)
  | .ite c x y => .ite c (swapImm a b x) (swapImm a b y)
  | .while x c y => .while (swapImm a b x) c (swapImm a b y)
  | .mov x (.imm w) => .mov x (.imm (if w = a then b else w))
  | .ext sym nr x args c => .ext sym nr x (args.map fun
      | .word (.imm w) => .word (.imm (if w = a then b else w))
      | arg => arg) c
  | s => s

/-- The program with `swapImm a b` applied to its main statement and to every function's body. -/
def swapImmTab (a b : UInt64) (tp : Flat.Tab.Prog) : Flat.Tab.Prog :=
  { tp with main := swapImm a b tp.main,
            funs := tp.funs.map fun f => { f with body := swapImm a b f.body } }

#eval show IO Unit from do
  let dir : System.FilePath := (← IO.getEnv "MP_UNIT_CHECK").getD ".lake/unit-check"
  Examples.writeUnits (dir / "units")
  IO.FS.createDirAll (dir / "refs")
  for e in Examples.registry do
    for t in targets do
      match compileWith (e.options {}) e.prog t with
      | .ok b => IO.FS.writeBinFile (dir / "refs" / s!"{e.name}.{t.name}") b
      -- arm64 compiles only on the module path, so the whole-program compile refuses it
      | .error err =>
        unless (err.splitOn "unsupported target").length > 1 do
          throw (IO.userError s!"{e.name} {t.name}: {err}")
  let some e := Examples.registry.find? (·.name == "exit42") | throw (IO.userError "no exit42")
  let u := (e.unitOf {} targets).force
  let seed : Except String Compile.Lowered → Except String Compile.Lowered :=
    Except.map fun l => { l with tab := swapImmTab 42 43 l.tab }
  let u' := { u with secs := u.secs.map fun s =>
    { s with code := { s.code with cands := s.code.cands.map fun (c, l) => (c, seed l) } } }
  if u' == u then throw (IO.userError "the seeded unit equals the unit of exit42")
  IO.FS.createDirAll (dir / "seeded")
  IO.FS.writeBinFile (dir / "seeded" / "exit42.mpu") (UnitFile.writeBytes u')
