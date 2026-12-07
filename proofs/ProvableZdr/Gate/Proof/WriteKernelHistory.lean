import ProvableZdr.Gate.Proof.WriteHistory
import ProvableZdr.Gate.Contracts.Wire.WriteReplyEffects
import ProvableZdr.Gate.Contracts.Sink.ResumeEdge
import ProvableZdr.Gate.Contracts.Coverage.KernelWalk
import ProvableZdr.Gate.Proof.Machine.HistoryInduction

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser Contracts.Wire CallSetup

/-- The resume handler's selection frame applies to the actual result
committed by the engine, including retries after stack growth. -/
theorem selected_pending_before_kept_resume {s u : KernelState} {tid answers es entry}
    (step : Engine.step P s (.resume tid answers) = .next u es)
    (kept : ∀ {r}, Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r →
      Coverage.Kept s.external r.kernel)
    (pending : SelectedPending u.external pid1 entry) : s.external.current = some pid1 := by
  obtain ⟨r,ran,kernel⟩ := Contracts.Sink.resume_run_result step
  exact (kept ran).selected (kernel ▸ pending.1)

/-- Assemble the first reply and credit retries using the actual kernel reply
handlers. The three inputs are the exported saved-entry, parent-frame and
resume-handler facts. -/
theorem pending_write_history_of_kernel
    (introduces : ∀ {h entry pre issue delay s w}, Invariant installed h s w →
      Contracts.Reply.EntryInterval h entry pre issue delay →
      ∃ pc, parentInstruction issue = some pc ∧ entry.returnPoint.rip = pc + 2)
    (frame : ∀ {h w} {e : Edge} {ctx : Machine.ThreadContext} (f : CallFrame),
      Invariant installed h e.before w → MachineInv e.before →
      Engine.step P e.before e.decision = .next e.after e.events → outstandingChild h ≠ none →
      Control.scrubContext e.before = some ctx → WrapperPeer f e)
    (resume : ∀ {h s w tid answers r}, Invariant installed h s w → MachineInv s →
      Syscalls.run s.external answers (Syscalls.resume tid) (Engine.cpuInfo P) = .ok r →
      Coverage.Kept s.external r.kernel ∧ ∀ new, r.kernel.task? pid1 = some new → new.phase = .user →
        ∃ old, s.external.task? pid1 = some old ∧ old.phase = .user) : PendingWriteHistory := by
  refine @pending_write_history_of_saved @reached_machineInv @introduces ?_
    (fun inv mi step => write_reply_excludes_pending inv mi inv.childSource step) ?_
  · intro h w e ctx f source accepted child visible
    exact frame f source (reached_machineInv source) accepted child visible
  · intro h s w tid answers u es entry inv mi accepted pending
    exact selected_pending_before_kept_resume accepted (fun ran => (resume inv mi ran).1) pending

end ProvableZdr.Gate.Proof
