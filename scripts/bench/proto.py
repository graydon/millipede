# Not part of the gate: writes a Lean module that times the verified translation of doc/decisions/elaborator.md.
import sys, random
sys.setrecursionlimit(100000)
# proto.py N K IFS : N functions of K word statements over two variables, every 4th an `if`
# when IFS is 1. Writes a Lean file that checks, by kernel `rfl`, that the generic denotation of
# each function's typed term is its normal form, the partially evaluated, bind-shaped term.
n, k, ifs = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3] == '1'
rnd = random.Random(2)
out = ["module", "", "public import Millipede.Meta", "public meta import Lean", "", "open Lean Elab Tactic in", "elab \"kernel_rfl\" : tactic => do", "  let g ← getMainGoal", "  let some (_, l, _) := (← g.getType).eq? | throwError \"not eq\"", "  g.assign (← Meta.mkEqRefl l)", "", "@[expose] public section",
       "set_option maxRecDepth 100000", "namespace Proto", "open Millipede", "",
       "inductive E where",
       "  | var (i : Nat) | lit (n : UInt64) | addW (a b : E) | xor (a b : E) | add (a b : E) | lt (a b : E)",
       "",
       "def E.eval {R : Type} (s : UInt64 × UInt64) : E → (UInt64 → Option R) → Option R",
       "  | .var 0, k => k s.1",
       "  | .var _, k => k s.2",
       "  | .lit n, k => k n",
       "  | .addW a b, k => a.eval s fun x => b.eval s fun y => k (x + y)",
       "  | .xor a b, k => a.eval s fun x => b.eval s fun y => k (x ^^^ y)",
       "  | .add a b, k => a.eval s fun x => b.eval s fun y => (Op.add x y).bind k",
       "  | .lt a b, k => a.eval s fun x => b.eval s fun y => k (if x < y then 1 else 0)",
       "",
       "inductive B where",
       "  | ret (e : E) | set (i : Nat) (e : E) (rest : B) | ite (c : E) (t f rest : B) | done",
       "",
       "def B.run (s : UInt64 × UInt64) : B → Option (UInt64 × UInt64)",
       "  | .ret e => e.eval s fun v => some (v, v)",
       "  | .set 0 e rest => e.eval s fun v => rest.run (v, s.2)",
       "  | .set _ e rest => e.eval s fun v => rest.run (s.1, v)",
       "  | .ite c t f rest => (c.eval s fun c => if c = 1 then t.run s else f.run s).bind fun s => rest.run s",
       "  | .done => some s",
       ""]
# a term of E as (lean IR, partially evaluated value term, partial?)
def expr(depth):
    if depth == 0 or rnd.random() < 0.3:
        r = rnd.random()
        if r < 0.4: return ("(.var 0)", "a", False)
        if r < 0.8: return ("(.var 1)", "b", False)
        c = rnd.randint(1, 999); return (f"(.lit {c})", f"({c} : UInt64)", False)
    op = rnd.choice(['addW', 'xor', 'addW', 'add'])
    return (op, expr(depth - 1), expr(depth - 1))
def ir(e):
    if isinstance(e[1], str): return e[0]
    return f"(.{e[0]} {ir(e[1])} {ir(e[2])})"
# partially evaluate an expression to a Lean term with continuation k(valueTerm) -> term
cnt = [0]
def pe(e, s, k):
    if isinstance(e[1], str):
        if e[0] == "(.var 0)": return k(f"{s}.1")
        if e[0] == "(.var 1)": return k(f"{s}.2")
        return k(e[1])
    op, a, b = e
    def ka(x):
        def kb(y):
            if op == 'addW': return k(f"({x} + {y})")
            if op == 'xor': return k(f"({x} ^^^ {y})")
            cnt[0] += 1; v = f"v{cnt[0]}"
            return f"(Op.add {x} {y}).bind fun {v} => {k(v)}"
        return pe(b, s, kb)
    return pe(a, s, ka)
for f in range(n):
    stmts = []
    for i in range(k):
        if ifs and i % 4 == 3:
            stmts.append(('ite', expr(1), expr(1)))
        else:
            stmts.append(('set', rnd.randint(0, 1), expr(2)))
    stmts.append(('ret', expr(2)))
    def irb(j):
        st = stmts[j]
        if st[0] == 'ret': return f"(.ret {ir(st[1])})"
        if st[0] == 'set': return f"(.set {st[1]} {ir(st[2])} {irb(j + 1)})"
        return f"(.ite (.lt {ir(st[1])} {ir(st[2])}) (.set 0 (.addW (.var 0) (.var 1)) .done) (.set 1 (.xor (.var 1) (.lit 7)) .done) {irb(j + 1)})"
    # the normal form: the run partially evaluated, with the state a pair `s`
    def peb(j, s):
        st = stmts[j]
        if st[0] == 'ret': return pe(st[1], s, lambda v: f"some ({v}, {v})")
        if st[0] == 'set':
            i = st[1]
            def kk(v):
                cnt[0] += 1; t = f"t{cnt[0]}"
                ns = f"({v}, {s}.2)" if i == 0 else f"({s}.1, {v})"
                return f"(let {t} := {ns}; {peb(j + 1, t)})"
            return pe(st[2], s, kk)
        cnt[0] += 1; s2 = f"s{cnt[0]}"
        cond = pe(('lt', st[1], st[2]), s, None) if False else None
        def kc(x):
            def kd(y):
                return (f"(some (if {x} < {y} then (1 : UInt64) else 0)).bind fun c => "
                        f"if c = 1 then some ({s}.1 + {s}.2, {s}.2) else some ({s}.1, {s}.2 ^^^ 7)")
            return pe(st[2], s, kd)
        return f"(({pe(st[1], s, kc)}).bind fun {s2} => {peb(j + 1, s2)})"
    out.append(f"def t{f} : B := {irb(0)}")
    out.append(f"def nf{f} (x y : UInt64) : Option (UInt64 × UInt64) := let s0 := (x, y); {peb(0, 's0')}")
    out.append(f"theorem bridge{f} : nf{f} = fun x y => B.run (x, y) t{f} := by kernel_rfl")
    out.append("")
out.append("end Proto")
print("\n".join(out))
