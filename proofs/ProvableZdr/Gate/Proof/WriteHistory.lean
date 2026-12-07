import ProvableZdr.Gate.Contracts.Wire.WritePendingPath
import ProvableZdr.Gate.Contracts.Wire.WriteResumeIssue

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- Provenance of the wrapper named by a pending reservation. Its initial
reply needs the CALL through the first reply. A resumed writer needs only
the matching SYSCALL after that same CALL. -/
def PendingWriteHistory : Prop :=
  ∀ {h s w d u es c pre issued old ch f next b j}, Invariant installed h s w → MachineInv s →
    PendingSend installed h ⟨s,d,u,es⟩ c w pre issued old ch f next b j →
    Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr = 1 →
    match d with
    | .reply _ => Nonempty (ReadyWritePath h pre issued)
    | .resume _ _ => ∃ z ∈ h.drop (pre.length+1), wireSyscallEntry issued z = true
    | _ => False

/-- The existing saved-entry issue theorem supplies the resume half of the
history. Only the initial reply needs a reconstruction of the wrapper path. -/
theorem pending_write_history_of_issue
    (first : ∀ {h s w answers u es c pre issued old ch f next b j}, Invariant installed h s w → MachineInv s →
      PendingSend installed h ⟨s,.reply answers,u,es⟩ c w pre issued old ch f next b j →
      Engine.step P s (.reply answers) = .next u es → (Edge.mk s (.reply answers) u es).call = some c →
      c.tid = pid1 → c.nr = 1 → Nonempty (ReadyWritePath h pre issued))
    (introduces : ∀ {h entry pre issue delay s w}, Invariant installed h s w →
      Contracts.Reply.EntryInterval h entry pre issue delay →
      ∃ pc, CallSetup.parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2) :
    PendingWriteHistory := by
  intro h s w d u es c pre issued old ch f next b j inv mi p step call pid nr
  cases d with
  | reply => exact first inv mi p step call pid nr
  | resume tid a =>
    obtain ⟨who,_⟩ := Contracts.Attempt.call_resume rfl call
    cases who.symm.trans pid
    exact resumed_write_issue inv mi p call nr (fun span => introduces inv span)
  | _ => cases call

/-- Initial replies and all credit retries have the history of the same
reserved CALL. The saved-entry provider identifies the issuing instruction,
and the machine and handler frames recover the first reply's full path. -/
theorem pending_write_history_of_saved
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (introduces : ∀ {h entry pre issue delay s w}, Invariant installed h s w →
      Contracts.Reply.EntryInterval h entry pre issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2)
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame),
      Invariant installed h e.before w → Engine.step P e.before e.decision = .next e.after e.events →
      outstandingChild h ≠ none → Control.scrubContext e.before = some ctx → WrapperPeer f e)
    (reply : ∀ {h s w a u es entry}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.reply a) = .next u es → ¬SelectedPending u.external pid1 entry)
    (resume : ∀ {h s w tid a u es entry}, Invariant installed h s w → MachineInv s →
      Engine.step P s (.resume tid a) = .next u es → SelectedPending u.external pid1 entry →
      s.external.current = some pid1) : PendingWriteHistory := by
  refine @pending_write_history_of_issue ?_ @introduces
  intro h s w a u es c pre issued old ch f next b j inv mi p _step call pid nr
  exact first_write_path_of_saved inv mi p call pid nr machine frame (fun span => introduces inv span) reply resume

end ProvableZdr.Gate.Proof
