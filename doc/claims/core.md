# Open claims of Core

The area of `Millipede/Core/` has no open claims. `Millipede.Core.Layout.roundTrip` proves that
the encoding of a value takes exactly its type's size and decodes back to the value, which is
what `lower` needs of the layout of values in memory.
