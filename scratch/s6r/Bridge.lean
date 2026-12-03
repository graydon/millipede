import Millipede.Core.Lawful
import Millipede.Compile.Linearize
import Millipede.Compile.Lower
namespace Millipede.Scratch.S6R
open Millipede

def pairC (a b : Ty) : Ctor [a, b] (.pair a b) :=
  ⟨"pair", .struct, fun | .cons x (.cons y .nil) => (x, y), none,
    some ⟨fun | .cons _ (.cons _ .nil) => rfl⟩⟩

def tupC (ps : List Ty) : Ctor ps (Ty.tup ps) := ⟨"tuple", .tuple, Flat.tupBuild ps, none, none⟩

abbrev P : Ty := .pair .u64 .u64
abbrev A : Ty := .arr .u64 4

/-- Swaps the two components of a pair reference, through its fields only. -/
def swapBody : Exp [] [P] (.pair .unit (.tup [P])) :=
  .let_ (.read (.field (.var .here) (Lens.fst .u64 .u64)))
  (.let_ (.read (.field (.var (.there .here)) (Lens.snd .u64 .u64)))
  (.assign (.field (.var (.there (.there .here))) (Lens.fst .u64 .u64)) (.var .here)
  (.assign (.field (.var (.there (.there .here))) (Lens.snd .u64 .u64)) (.var (.there .here))
  (.mk (tupC [.unit, P]) (.cons (.lit ()) (.cons (.var (.there (.there .here))) .nil))))))

def swapProg : Program where
  State := A
  init := .atom (.lit #v[1, 2, 3, 4])
  step := .callRefB "swapPair" (fun _ => True) swapBody
    (.mut (.pair2 (.var .here) (.lit 0) (.lit 3)) .nil) (.atom (.var (.there .here)))

/-- Reads element 2 of an owned array and hands back a scalar `&mut` unchanged. -/
def gBody : Exp [] [A, .u64] (.pair .u64 (.tup [.u64])) :=
  .let_ (.read (.index (.var .here) (.lit 2)))
  (.mk (tupC [.u64, .u64]) (.cons (.var .here) (.cons (.var (.there (.there .here))) .nil)))

abbrev S : Ty := .pair A .u64

def gProg : Program where
  State := S
  init := .atom (.lit (#v[1, 2, 3, 4], 0))
  step := .let_ (.read (.field (.var .here) (Lens.fst A .u64)))
    (.callRefB "g" (fun _ => True) gBody
      (.own (.var .here) (.mut (.field (.var (.there .here)) (Lens.snd A .u64)) .nil))
      (.read (.var (.there (.there .here)))))

def fm : FrameModel := ⟨fun w => 8 * (w + 2), fun h => by omega⟩

def bridge (p : Program) : String :=
  match Flat.lower p with
  | .error e => s!"lower refused: {e}"
  | .ok fp =>
    let L := Lin.linearize fp p.mainData
    let datas := L.funs.map fun f => (f.name, f.data)
    s!"memOk {p.step.memOk} Lin {L.stackBytes fm} stackOwn {p.stackOwn fm} ok {decide (L.stackBytes fm ≤ p.stackOwn fm)} data {datas}"

#eval IO.println (bridge swapProg)
#eval IO.println (bridge gProg)
end Millipede.Scratch.S6R
