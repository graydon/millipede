module

public import Millipede.Examples.Ssh.Session

/-!
# Tests of the SSH-2.0 and SFTP v3 session monitor and transport refinement

Checks that `sessionMonitor` accepts a complete five-stage SSH + SFTP transcript, refines
`Transport.transportMonitor`, and rejects SFTP or channel messages before their prerequisite
stages. Also checks the two-party turn-based `sshGlobal` transcript.
-/

namespace Millipede.Tests.Programs.SshSession

open Millipede Millipede.Lib.Ssh Millipede.Examples.Ssh.Session Millipede.Trace

/-- A complete five-stage session trace: banner, KEXINIT, KEX, NEWKEYS, service, auth,
channel open, subsystem sftp, SFTP init/version/open/handle/close/status, channel close. -/
def fullTrace : List SessionMsg :=
  [ .banner
  , .packet 20
  , .packet 30
  , .packet 21
  , .packet 5
  , .packet 50
  , .packet 52
  , .packet 90
  , .packet 98
  , .sftp 1
  , .sftp 3
  , .sftp 4
  , .packet 97
  , .close
  ]

example : sessionMonitor.run sessionMonitor.start fullTrace = some .closed := by decide +kernel

example : transportMonitor.run transportMonitor.start
    (fullTrace.filterMap SessionMsg.toTransport?) = some .connected := by decide +kernel

example : sessionMonitor.run sessionMonitor.start [.banner, .sftp 1] = none := by decide +kernel

example : sessionMonitor.run sessionMonitor.start [.banner, .packet 20, .packet 90] = none := by
  decide +kernel

example : sessionMonitor.run sessionMonitor.start
    [.banner, .packet 20, .packet 30, .packet 21, .packet 5, .packet 51] = some .rejected := by
  decide +kernel

/-- A complete two-party global transcript accepted by `sshGlobal`. -/
def fullGlobalTrace : List (Msg SessionMsg) :=
  [ ⟨.toClient, .banner⟩
  , ⟨.toServer, .packet 20⟩
  , ⟨.toServer, .packet 30⟩
  , ⟨.toServer, .packet 21⟩
  , ⟨.toServer, .packet 5⟩
  , ⟨.toServer, .packet 50⟩
  , ⟨.toClient, .packet 52⟩
  , ⟨.toServer, .packet 90⟩
  , ⟨.toClient, .packet 91⟩
  , ⟨.toServer, .packet 98⟩
  , ⟨.toClient, .packet 99⟩
  , ⟨.toServer, .sftp 1⟩
  , ⟨.toClient, .sftp 2⟩
  , ⟨.toServer, .sftp 3⟩
  , ⟨.toClient, .sftp 102⟩
  , ⟨.toServer, .sftp 4⟩
  , ⟨.toClient, .sftp 101⟩
  , ⟨.toServer, .packet 97⟩
  ]

example : sshGlobal.run sshGlobal.start fullGlobalTrace = some .closed := by decide +kernel

example : ¬ SessionPhase.Step .init .authenticated := by
  intro h; cases h

example : ¬ SessionPhase.Step .bannerExchanged .channelOpen := by
  intro h; cases h

example : ¬ SessionPhase.Step .userAuth .sftpReady := by
  intro h; cases h

example : ¬ SessionPhase.Step .closed .authenticated := by
  intro h; cases h

end Millipede.Tests.Programs.SshSession
