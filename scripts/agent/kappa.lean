import Tests.Differential.SlotFuncs
import Tests.Differential.LoopFuncs
import Tests.Differential.PairFuncs
import Tests.Differential.InPlaceFuncs
import Tests.Differential.Cost
import Tests.Differential.IoTest
import Millipede.Top.Examples
import Tests
import Tests.Differential.Main

/-! # The calibration of `X64.costModel`, `A64.costModel` and `RV64.costModel`

Each target's cost model (`X64.costModel` in Millipede/Target/X64/Select.lean, `A64.costModel` in
Millipede/Target/A64/Select.lean) charges machine instructions per Core construct, and `compile`
refuses a program whose selected code the charges do not cover (the target's `budgetOk`). This
tool searches for small weights for which every test program passes that check. The programs are
every differential harness, every cost program, every `mpc` instance, the key-value server and
the test programs below, each as written, with every Core pass on and with every pass but one, and
each at the three backend settings the gate compiles with (`KAPPA_MODES`, default
`default,slots,noabi`).

The search starts from `start`, which gives each construct roughly the instructions of its
selected code on the common path, and scales all of it until every program is covered. The
budget check lets the weights of one step pay for each other's instructions, so many weightings
cover the same programs; the search then lowers each weight in turn to the least value that still
covers every program, twice over, beginning with the weights that loops multiply. It prints the
result with a margin of `KAPPA_MARGIN` percent (25 by default), rounded up. Without `KAPPA_FULL`
it only checks the installed model. `KAPPA_START` replaces the scaled start, `KAPPA_FLOOR` gives the
least value of each weight in the descent and `KAPPA_PASSES` the number of passes (2). With
`KAPPA` set to fifteen weights in the order of
`fields` it checks those, on the programs optimised at those weights.

Run it after `lake build Tests` with `KAPPA_FULL=1 lake env lean scripts/agent/kappa.lean`, which takes
about half an hour. For arm64 set `MP_TARGET=arm64-linux`, for RV64 `MP_TARGET=rv64-linux`. It is
not part of the build. -/

open Millipede Millipede.Tests.Differential

def progs : List (String × Program) :=
  (allFuncs.map fun f => (f.name, f.program)) ++ costProgs ++
  (Examples.registry.map fun e => (e.name, e.prog)) ++ [("io", Tests.Differential.ioProg)] ++
  [("catProg", Tests.ByteBuf.catProg), ("tProg", Tests.Bytes.tProg), ("ptCount", Tests.Lin.ptCount),
   ("ptProgL", Tests.LoopRef.ptProg), ("ptProg", Tests.Lower.ptProg), ("swapProg", Tests.PairRef.swapProg),
   ("wideProg", Tests.Top.wideProg), ("wideExit", Tests.Top.wideExit), ("narrowProg", Tests.Top.narrowProg),
   ("dropResult", Tests.Top.dropResult), ("tally", Examples.PoolTally.prog),
   ("kvsrv", Tests.FormatKV.kvsrv)]

/-- The environment variable `MP_TARGET`: `arm64-linux` or `rv64-linux`, else x64 is calibrated. -/
def tname : Option String := (unsafe unsafeIO (IO.getEnv "MP_TARGET")).toOption.join

/-- Whether the target calibrated is arm64, and whether it is RV64. -/
def a64 : Bool := tname == some "arm64-linux"
def rv64 : Bool := tname == some "rv64-linux"

/-- The weights that `KAPPA` gives (fifteen comma-separated numbers in the order of `fields`). -/
def given : Option (List Nat) :=
  (unsafe unsafeIO (IO.getEnv "KAPPA")).toOption.join.map fun ks => (ks.splitOn ",").map String.toNat!

/-- The target's installed cost model and frame model. -/
def installed : CostModel := if a64 then A64.costModel else if rv64 then RV64.costModel else X64.costModel
def frameModel : FrameModel := if a64 then A64.frameModel else if rv64 then RV64.Select.frameModel else X64.frameModel

/-- The settings that the gate compiles with: the default, no preserved register locations and
calls under the caller-saves convention (`MP_ABI=0`). `KAPPA_MODES` selects some of them by
name. -/
def allModes : List (String × Compile.Options) :=
  [("default", {}), ("slots", { regs := some 0 }), ("noabi", { abi := false })]

def modes : List (String × Compile.Options) :=
  match (unsafe unsafeIO (IO.getEnv "KAPPA_MODES")).toOption.join with
  | some m => allModes.filter fun (n, _) => (m.splitOn ",").contains n
  | none => allModes

/-- The Core pass configurations: none, all, and all but one for each pass. -/
def configs : List (String × Opt.Config) :=
  [("", Opt.Config.none), ("+opt", Opt.Config.all)] ++
    Opt.names.map fun n => (s!"+opt-{n}", Opt.Config.all.off n)

/-- `l.map f` with the elements computed on parallel tasks, in chunks of `n`, since the search
evaluates thousands of programs at each weighting. -/
def pmap {α β : Type} (f : α → β) (l : List α) (n : Nat := 8) : List β :=
  ((List.range ((l.length + n - 1) / n)).map fun i =>
    Task.spawn fun _ => ((l.drop (i * n)).take n).map f).flatMap fun t => t.get

/-- Each program in each configuration of `configs`, optimised at cost model `costModel0` (`compile`
optimises at the cost model it then checks), linearized and allocated as `compile` does in each
mode of `modes`. -/
def lins (costModel0 : CostModel) : List (String × Lin.Prog × Compile.Options) :=
  let jobs := (List.range modes.length).flatMap fun mi => (List.range progs.length).flatMap fun pi =>
    (List.range configs.length).map fun ci => (mi, pi, ci)
  (pmap (fun ((mi, pi, ci) : Nat × Nat × Nat) =>
    match modes[mi]?, progs[pi]?, configs[ci]? with
    | some (mn, o), some (n, p), some (cn, c) =>
     let q := c.optimize costModel0 frameModel p
     match Flat.lower q with
     | .ok fp => match (if a64 then Compile.a64Prep o else if rv64 then Compile.rv64Prep o else Compile.x64Prep o)
        (Lin.linearize fp q.memBytes) with
       | .ok P => some (s!"{n}{cn}/{mn}", P, o)
       | .error _ => none
     | .error _ => none
    | _, _, _ => none) jobs 4).filterMap id

/-- Each program with its instruction counts as `compile` uses them, computed once: at the
backend's register locations and selection options and its validated live sets
(`RegAlloc.Live.of`). -/
def countsOf (costModel0 : CostModel) : List (String × Lin.Prog × Sel.Counts) :=
  pmap (fun (n, P, o) =>
    let lvo := RegAlloc.Live.of P
    (n, P, if a64 then RegAlloc.A64Reg.counts (Compile.a64K o) (Compile.a64C o) o.selA64 lvo
      else if rv64 then
        RV64.Select.counts (Compile.rv64K o) (Compile.rv64C o) o.selRV64 lvo
          (RV64.Select.farOf (Compile.rv64K o) (Compile.rv64C o) P o.selRV64)
      else X64.counts (Compile.x64K o) (Compile.x64C o) o.selX64 lvo)) (lins costModel0) 4

/-- The counts `c` of program `P` read from a table built once, which the search evaluates at
many weights, and not selected again at each evaluation. -/
def memo (P : Lin.Prog) (c : Sel.Counts) : Sel.Counts :=
  let tab : Array (Array Nat) :=
    (P.funs.mapIdx fun i fn => (fn.code.mapIdx fun pc ins => c.ins P i pc fn ins).toArray).toArray
  { c with ins := fun _ i pc _ _ => (tab[i]?.bind (·[pc]?)).getD 0 }

/-- The programs of the search, optimised at the installed weights. -/
def withCounts : List (String × Lin.Prog × Sel.Counts) :=
  pmap (fun (n, P, c) => (n, P, memo P c)) (countsOf installed) 4

/-- The target's budget check on the program as `compile` selects it, which is after the validated
allocation (`Compile.x64Prep`, `Compile.a64Prep`), at the counts of `withCounts`. -/
def budgetOk (costModel : CostModel) (P : Lin.Prog) (c : Sel.Counts) : Bool :=
  Sel.budgetOk c costModel P (Sel.potential c costModel P).get

def okWith (costModel : CostModel) : List String :=
  (pmap (fun (n, P, c) => if budgetOk costModel P c then none else some n) withCounts 16).filterMap id

def fields : List String :=
  ["word", "mem", "place", "ref", "ctor", "atom", "let_", "ite", "prim", "div", "call", "match_",
   "ext", "loop", "iter"]

def getF (costModel : CostModel) : String → Nat
  | "atom" => costModel.atom | "let_" => costModel.let_ | "ite" => costModel.ite | "prim" => costModel.prim | "div" => costModel.div
  | "loop" => costModel.loop | "iter" => costModel.iter | "call" => costModel.call | "ctor" => costModel.ctor
  | "match_" => costModel.match_ | "ext" => costModel.ext | "word" => costModel.word | "place" => costModel.place
  | "mem" => costModel.mem | "ref" => costModel.ref | _ => 0

def setF (costModel : CostModel) (f : String) (v : Nat) : CostModel :=
  match f with
  | "atom" => { costModel with atom := v } | "let_" => { costModel with let_ := v } | "ite" => { costModel with ite := v }
  | "prim" => { costModel with prim := v } | "div" => { costModel with div := v } | "loop" => { costModel with loop := v }
  | "iter" => { costModel with iter := v } | "call" => { costModel with call := v } | "ctor" => { costModel with ctor := v }
  | "match_" => { costModel with match_ := v } | "ext" => { costModel with ext := v } | "word" => { costModel with word := v }
  | "place" => { costModel with place := v } | "mem" => { costModel with mem := v } | "ref" => { costModel with ref := v }
  | _ => costModel

def showK (costModel : CostModel) : String :=
  ", ".intercalate (fields.map fun f => s!"{f} := {getF costModel f}")

/-- Binary search the least value of one weight (others fixed) keeping every program covered. -/
partial def least (costModel : CostModel) (f : String) (lo hi : Nat) : Nat :=
  if lo ≥ hi then hi
  else
    let mid := (lo + hi) / 2
    if (okWith (setF costModel f mid)).isEmpty then least costModel f lo mid else least costModel f (mid + 1) hi

/-- The order of the descent: the weights that loops multiply first, so that they are lowered
before the others absorb the instructions they pay for. -/
def order : List String :=
  ["prim", "iter", "word", "mem", "place", "atom", "let_", "ite", "ctor", "match_", "ref", "div",
    "loop", "ext", "call"]

/-- Fifteen comma-separated weights from environment variable `v`, in the order of `fields`. -/
def envK (v : String) : Option CostModel :=
  (unsafe unsafeIO (IO.getEnv v)).toOption.join.map fun ks =>
    (fields.zip ((ks.splitOn ",").map String.toNat!)).foldl (fun costModel (f, n) => setF costModel f n) installed

/-- The least value of each weight in the descent: `KAPPA_FLOOR`, or 0. -/
def floor : CostModel := (envK "KAPPA_FLOOR").getD (fields.foldl (fun costModel f => setF costModel f 0) installed)

/-- Lower each weight in turn to the least value, not below `floor`, at which every program still
passes, the others fixed, for `n` passes over the weights; each step is printed. -/
def descend (costModel : CostModel) : Nat → IO CostModel
  | 0 => pure costModel
  | n + 1 => do
    let mut costModel := costModel
    for f in order do
      let v := least costModel f (min (getF floor f) (getF costModel f)) (getF costModel f)
      let why := if v > getF floor f then s!", {v - 1} refuses {(okWith (setF costModel f (v - 1))).take 4}" else ""
      IO.println s!"  {f}: {getF costModel f} → {v}{why}"
      costModel := setF costModel f v
    descend costModel n

/-- Every weight raised by `m` percent, rounded up. -/
def withMargin (m : Nat) (costModel : CostModel) : CostModel :=
  fields.foldl (fun costModel f => setF costModel f ((getF costModel f * (100 + m) + 99) / 100)) costModel

/-- The starting proportions: roughly the instructions of each construct's selected x64 code on
its common path. -/
def start : CostModel :=
  [("word", 3), ("mem", 3), ("place", 2), ("ref", 3), ("ctor", 3), ("atom", 3), ("let_", 1),
    ("ite", 3), ("prim", 4), ("div", 6), ("call", 15), ("match_", 3), ("ext", 8), ("loop", 4),
    ("iter", 4)].foldl (fun costModel (f, v) => setF costModel f v) installed

/-- Every weight of `start` scaled to `p` percent, rounded up. -/
def scaleS (p : Nat) : CostModel :=
  fields.foldl (fun costModel f => setF costModel f ((getF start f * p + 99) / 100)) start

/-- The least percentage, from `lo` to `hi`, at which `scaleS p` covers every program. -/
partial def leastScaleS (lo hi : Nat) : Nat :=
  if lo ≥ hi then hi
  else
    let mid := (lo + hi) / 2
    if (okWith (scaleS mid)).isEmpty then leastScaleS lo mid else leastScaleS (mid + 1) hi

def calibrate : IO Unit := do
  IO.println s!"target {if a64 then "arm64" else if rv64 then "rv64" else "x64"}, modes {modes.map (·.1)}, {withCounts.length} programs"
  -- `KAPPA` = fifteen comma-separated weights in the order of `fields`: check those instead, on
  -- the programs optimised at those weights
  if let some vs := given then
    let costModel := (fields.zip vs).foldl (fun costModel (f, v) => setF costModel f v) installed
    let refused := (pmap (fun (n, P, c) => if budgetOk costModel P (memo P c) then none else some n) (countsOf costModel) 4).filterMap id
    IO.println s!"costModel ({showK costModel}) refuses: {refused}"
    return
  IO.println s!"installed costModel ({showK installed}) refuses: {okWith installed}"
  if (← IO.getEnv "KAPPA_FULL").isNone then return
  -- the starting proportions scaled until every program is covered (or `KAPPA_START`), then each
  -- weight lowered in turn to its least value
  let startModel ← match envK "KAPPA_START" with
    | some costModel => pure costModel
    | none => do
      let p := leastScaleS 1 10000
      IO.println s!"the starting weights at {p}%"
      pure (scaleS p)
  unless (okWith startModel).isEmpty do
    IO.println s!"the starting weights do not cover {okWith startModel}"
    return
  IO.println s!"the starting weights cover every program: {showK startModel}"
  let leastModel ← descend startModel (((← IO.getEnv "KAPPA_PASSES").bind String.toNat?).getD 2)
  IO.println s!"least weights: {showK leastModel}; refuses: {okWith leastModel}"
  let m := ((← IO.getEnv "KAPPA_MARGIN").bind String.toNat?).getD 25
  let marginModel := withMargin m leastModel
  IO.println s!"with a margin of {m}%: {showK marginModel}; refuses: {okWith marginModel}"

#eval calibrate
