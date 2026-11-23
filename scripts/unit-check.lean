import Millipede

/-! The Lean half of `scripts/unit-check.sh`. In the directory that `MP_UNIT_CHECK` names it writes
`units/NAME.mpu`, the unit file of every program of `Examples.registry` made by the frontend, and
`refs/NAME.TARGET`, the image that `compile` gives in process for every target. For the self-test
it writes `seeded/exit42.mpu`, the unit of `exit42` with every immediate 42 of its Flat programs
replaced by 43. -/

open Millipede

/-- The statement with every immediate operand `a` of a move or an extern call replaced by `b`. -/
def swapImm (a b : UInt64) : Flat.Stmt → Flat.Stmt
  | .seq x y => .seq (swapImm a b x) (swapImm a b y)
  | .ite c x y => .ite c (swapImm a b x) (swapImm a b y)
  | .while x c y => .while (swapImm a b x) c (swapImm a b y)
  | .call n fr body ret args dst => .call n fr (swapImm a b body) ret args dst
  | .mov x (.imm w) => .mov x (.imm (if w = a then b else w))
  | .ext sym nr x args => .ext sym nr x (args.map fun
      | .word (.imm w) => .word (.imm (if w = a then b else w))
      | arg => arg)
  | s => s

#eval show IO Unit from do
  let dir : System.FilePath := (← IO.getEnv "MP_UNIT_CHECK").getD ".lake/unit-check"
  Examples.writeUnits (dir / "units")
  IO.FS.createDirAll (dir / "refs")
  for e in Examples.registry do
    for t in targets do
      match compile e.prog t with
      | .ok b => IO.FS.writeBinFile (dir / "refs" / s!"{e.name}.{t.name}") b
      | .error err => throw (IO.userError s!"{e.name} {t.name}: {err}")
  let some e := Examples.registry.find? (·.name == "exit42") | throw (IO.userError "no exit42")
  let u := (e.unitOf {} targets).force
  let seed : Except String Compile.Lowered → Except String Compile.Lowered :=
    Except.map fun l => { l with flat := { l.flat with main := swapImm 42 43 l.flat.main } }
  let u' := { u with secs := u.secs.map fun s =>
    { s with code := { s.code with cands := s.code.cands.map fun (c, l) => (c, seed l) } } }
  if u' == u then throw (IO.userError "the seeded unit equals the unit of exit42")
  IO.FS.createDirAll (dir / "seeded")
  IO.FS.writeBinFile (dir / "seeded" / "exit42.mpu") (UnitFile.writeBytes u')
