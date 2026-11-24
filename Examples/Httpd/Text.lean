module

public import Millipede.Meta.MpDef
public import Examples.Httpd.Bytes
meta import Millipede.Meta.MpDef
meta import Examples.Httpd.Bytes

@[expose] public section

/-!
# Constant text

An `mp def` cannot take or return a string, and a string literal can only be passed to an extern,
so a constant such as a status line or a header name is an array of bytes. The command
`mp_text n := "s"` defines `n` as an `mp def` that returns the bytes of the ASCII string `s` as an
`Arr UInt8 k`, where `k` is their number, with the contract that the array's elements are
`bs "s"`, and proves the same fact as `n.bytes`. It also defines the word constant `nLen`, the
number of bytes, which code can compare with. Code passes the text as `f (&n)`, or a part of it as
`f (&n[lo...<hi])`, and a proof turns the slice's bytes into `bs "s"` with `n.bytes`.
-/

namespace Httpd

open Millipede

mp policy httpdPol

/-- `mp_text n := "s"` defines `n` as an `mp def` returning the bytes of `s`, `n.bytes`, and the
length `nLen`. -/
syntax "mp_text " ident " := " str : command

macro_rules
  | `(mp_text $n := $s) => do
    let bytes := s.getString.toList.map fun c => c.toNat
    let lits := bytes.toArray.map fun b => Lean.Syntax.mkNumLit (toString b)
    let len := Lean.Syntax.mkNumLit (toString bytes.length)
    let thm := Lean.mkIdent (n.getId ++ `bytes)
    let res := Lean.mkIdent `result
    let spec := Lean.mkIdent (n.getId ++ `spec)
    let lenId := Lean.mkIdent (n.getId.appendAfter "Len")
    `(set_option mp.autoSpec false in
      mp def $n ensures Vector.toList $res = bs $s : Arr UInt8 $len := #v[$lits,*]
      /-- The bytes of the text. -/
      mp prove $spec:ident := Spec.triple_of_run fun _ => rfl
      theorem $thm : ($n).run.toList = bs $s := rfl
      /-- The number of bytes of the text. -/
      def $lenId : UInt64 := $len)

end Httpd
