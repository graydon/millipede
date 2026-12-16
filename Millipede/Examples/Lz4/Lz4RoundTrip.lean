module

public import Millipede.Examples.Lz4.Lz4Decode
public import Millipede.Examples.Lz4.Lz4Encode

/-!
# The LZ4 block codec's round trip

`encode_decode` puts the specifications of `encodeBlock` and `decodeBlock` together: a block that
`encodeBlock` wrote, handed to `decodeBlock` with an output of at least the input's length,
decompresses to the input. It holds for every table of hashes the compressor starts from, and
for any array whose first bytes are the block, because the decoder reads only the length it is
given. `encodeBlock` writes a block whenever its output has the room of `Spec.compressBound` of
its input, which its own specification says.
-/

@[expose] public section

namespace Millipede.Examples.Lz4

open Millipede

theorem encode_decode {n m : Nat} {src dst : Slice UInt8} {hashes hashes' : Vector UInt64 4096}
    {dst' : Vector UInt8 dst.toList.length} {k : Nat}
    (henc : encodeBlock.Post src hashes dst (ok k) hashes' dst')
    {block : Vector UInt8 n} (hblock : block.toList.take k = dst'.toList.take k)
    {out out' : Vector UInt8 m} {result : Result Unit Nat} (hm : src.len ≤ m)
    (hdec : decodeBlock.Post block k out result out') :
    result = ok src.len ∧ out'.toList.take src.len = src.toList := by
  obtain ⟨-, hd⟩ := henc.2 k rfl
  have h := (hdec.2 src.toList).1 (by rw [hblock]; exact Spec.decompress_of_encodes hd hm)
  simpa using h

end Millipede.Examples.Lz4
