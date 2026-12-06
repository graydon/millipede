# Open claims of Core

These claims of `Millipede/Core/` are what `lower` needs of the layout of values in memory.

- `Millipede.Core.Layout.RoundTrip.Statement`: the encoding of a value of a type takes exactly
  the type's size and decodes back to the value. Blocked by the lemmas on reading a window of a
  list of bytes built by appending encodings, which the proof by induction over types needs.
