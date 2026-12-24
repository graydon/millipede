module

public import Millipede.Meta
public import Millipede.Lib.Parser
public import Millipede.Lib.Codec

namespace Millipede.Tests.Programs.MetaCodec

open Millipede
open Millipede.Lib

public mp codec Header where
  tag #b"MP\x01\x00"
  kind : u8
  seq : be4
  len : le2
  ts : be8

#check Header.wf
#check Header.byteLen
#check Header.parseSpec
#check Header.encodeSpec
#check Header.parseSpec_encodeSpec
#check Header.decode.spec
#check Header.encode.spec

#print axioms Header.parseSpec_encodeSpec
#print axioms Header.decode.spec
#print axioms Header.encode.spec

mp unit

public mp codec SmallTag where
  tag "OK"
  code : u8

#check SmallTag.wf
#check SmallTag.parseSpec_encodeSpec
#check SmallTag.decode.spec
#check SmallTag.encode.spec

/--
error: unsupported codec field type `u16`; expected u8, be2, le2, be4, le4, be8, or le8
-/
#guard_msgs in
mp codec BadField where
  x : u16

/--
error: a tactic block is not part of `mp codec`: it runs while the declaration is elaborated, where it could read the body of another function and leave only what it chose; write the value as a term
-/
#guard_msgs in
mp codec BadTactic where
  tag (by exact #b"MP")

end Millipede.Tests.Programs.MetaCodec
