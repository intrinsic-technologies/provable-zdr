import ProvableZdr.Gate.Proof.ReadEmission

/-!
# The outcomes of a PID-1 read at the read site

The read analogue of `WriteOutcome`. `Vsock.receive` emits nothing; it returns
copied data, returns zero or an error (EOF, shutdown, `ENOTCONN`, `EFAULT`,
`EAGAIN`, a pending error, or `EINTR` on a resume), or blocks the caller.
`ReadOutcome` records exactly what `ReadReplyData` and the frame need from each
case, and `readCallOutcome_of` assembles `ReadCallOutcome` from named parts.
-/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude Contracts.Wire GateContract

/-- How a PID-1 `read` edge ends. -/
inductive ReadOutcome (e : Edge) (c : Call) : Prop
  /-- `n > 0` bytes were copied into the caller's buffer. -/
  | data {n : Int} {bs : ByteArray} (result : c.result = some n) (positive : 0 < n)
      (copy : returnedBytes e c c.args.arg2 = some bs) (size : bs.size = n.toNat)
      (bound : bs.size ≤ c.args.arg3.toNat) (empty : e.events = [])
  /-- EOF, shutdown, or an error return. -/
  | ended {n : Int} (result : c.result = some n) (nonpositive : n ≤ 0) (empty : e.events = [])
  /-- The caller blocked, or the edge returned without a result yet. -/
  | waiting (result : c.result = none) (empty : e.events = [])

theorem ReadOutcome.empty {e c} (o : ReadOutcome e c) : e.events = [] := by
  cases o <;> assumption

theorem ReadOutcome.output {e c} (o : ReadOutcome e c) : e.events.filterMap installed.vsock.output = [] := by
  rw [o.empty]; rfl

/-- The monitor's ready index (named premise; a property of the monitor
fold): with no attempt active, the ready counter equals the number of
attempts started. -/
def MonitorReadyIndex : Prop :=
  ∀ {h s w}, Invariant installed h s w → ∀ k i, (monAt installed h).session.phase = .ready k i →
    (monAt installed h).active = none → i = (monAt installed h).attempts.size

theorem ReadOutcome.replyData {h e c} (o : ReadOutcome e c)
    (index : ∀ k i, (monAt installed h).session.phase = .ready k i →
      (monAt installed h).active = none → i = (monAt installed h).attempts.size) :
    ReadReplyData h e c := by
  cases o with
  | data result positive copy size bound =>
    refine ⟨fun ret eq _ => ?_,index⟩
    obtain rfl := Option.some.inj (result.symm.trans eq)
    exact ⟨_,copy,size,bound⟩
  | ended result nonpositive =>
    exact ReadReplyData.of_nonpositive (fun n eq => by
      obtain rfl := Option.some.inj (result.symm.trans eq); exact nonpositive) index
  | waiting result =>
    exact ReadReplyData.of_nonpositive (fun n eq => by rw [result] at eq; cases eq) index

/-- Handler classification of a PID-1 `read` at the read site (named premise;
the read analogue of the write side's `classified_outcome`). -/
def ReadCallClassified : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    ReadOutcome ⟨s,d,u,es⟩ c

/-- The monitor is receiving on the second socket when PID 1 reads at the
read site (named premise; from the read wrapper cut). -/
def ReadSitePhase : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    Receiving (monAt installed h).session.phase ∧ (socketHistory installed (history h)).creations = 2

/-- The kernel frame of a PID-1 `read` completion (named premise; genpair's
per-number reply-frame library, nr 0). -/
def ReadReplyFrame : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    ReadKernelFrame ⟨s,d,u,es⟩

/-- The successor invariant after a PID-1 `read` at the read site (named premise). -/
def ReadSiteSuccessor : Prop :=
  ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s → siteAt h s = .readFrame →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 0 →
    ReadSuccessor h ⟨s,d,u,es⟩ w

theorem readCallOutcome_of (classified : ReadCallClassified) (index : MonitorReadyIndex)
    (phase : ReadSitePhase) (frame : ReadReplyFrame) (successor : ReadSiteSuccessor) :
    ReadCallOutcome := by
  intro h s w d u es c inv mi site step call pid nr
  obtain ⟨reading,second⟩ := phase inv mi site step call pid nr
  exact ⟨reading,second,frame inv mi site step call pid nr,
    (classified inv mi site step call pid nr).replyData (index inv),
    successor inv mi site step call pid nr⟩

end ProvableZdr.Gate.Proof
