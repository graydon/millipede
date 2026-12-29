module

public import Millipede.Tests.Programs.Aead
public import Millipede.Tests.Programs.Blake2s
public import Millipede.Tests.Programs.Containers
public import Millipede.Tests.Programs.CostSized
public import Millipede.Tests.Programs.CostCalls
public import Millipede.Tests.Programs.Deflate
public import Millipede.Tests.Programs.GenericHeadline
public import Millipede.Tests.Programs.HeadlineBridge
public import Millipede.Tests.Programs.GenericViews
public import Millipede.Tests.Programs.Inline
public import Millipede.Tests.Programs.LibFmt
public import Millipede.Tests.Programs.LibUtf8Path
public import Millipede.Tests.Programs.Lz4
public import Millipede.Tests.Programs.MapLinks
public import Millipede.Tests.Programs.MetaCodec
public import Millipede.Tests.Programs.Network
public import Millipede.Tests.Programs.SshSession
public import Millipede.Tests.Programs.X25519

/-!
# The tests of programs written in Millipede

These tests import modules of `Millipede/Lib/` and `Millipede/Examples/`, so they belong to the
library `MillipedeTestsPrograms`, which is not precompiled, and `Millipede.Tests` does not import
them. A precompiled module that imports a module of a library that is not precompiled loads two
copies of the compiler's native code, and the second copy registers `declExt` again; the note
"Tests that import programs" of `doc/decisions.md` gives the cause.
-/
