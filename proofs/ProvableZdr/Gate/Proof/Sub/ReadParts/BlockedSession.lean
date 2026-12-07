import ProvableZdr.Gate.Proof.ReadOutcome

/-!
# The session of a blocked PID-1 read (named premise)

`ReadBlockedSession` is the fact the `reading` wire field needs when PID 1's read at the
read site blocks again: its resume is the same call on the same session description.
This file holds only the statement, so its proof can import it without the wire proof.
-/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude GateContract

/-- At a PID-1 read at the read site that leaves PID 1 blocked, the saved entry keeps
the call's arguments, the saved wait names the call's session description first, and
that description is still open on the same socket, connected to `(3,5000)` (named
premise). -/
def ReadBlockedSession : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    ∀ (ch : SessionFd) task entry wait, ch.call installed ⟨s,d,u,es⟩ c →
      u.external.task? pid1 = some task → task.phase = .blocked entry wait →
      Engine.syscallArguments entry.context = c.args ∧ wait.references.head? = some ch.ofd ∧
      ∃ file, u.external.openFiles.openFiles.get? ch.ofd = some file ∧
        installed.vsock.socketId file = some ch.socket ∧ installed.vsock.peer u file = some (3,5000)

end ProvableZdr.Gate.Proof.ReadParts
