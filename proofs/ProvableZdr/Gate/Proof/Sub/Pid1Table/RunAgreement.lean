import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser Pid1OpenSites

/-- The frame at one skipped completion, given the machine states before that edge. -/
def ArchivedFrame : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s →
    Engine.step P s d = .next u es →
    ((∃ answers, d = .reply answers) ∨ ∃ tid answers, d = .resume tid answers) →
    NoPid1FdCompletion d s → (∀ e ∈ h, MachineInv e.before) → ForkHistory.Pid1FdsEq s.external u.external

theorem archivedFrame : ArchivedFrame :=
  fun prior machine edge kind skipped earlier => KernelFrame.pid1Fds_frame_at prior machine
    (KernelFrame.AllEntriesBacked.of_prefix prior.reached prior earlier) edge kind skipped

/-- PID 1's ledger agrees with its descriptor table along the given history. Each skipped
reply or resume uses backing reconstructed from the machine states before that edge. -/
theorem ArchivedFrame.ledgerAgrees (frame : ArchivedFrame) {h s w} (inv : Invariant installed h s w)
    (archive : ∀ e ∈ h, MachineInv e.before) : Agrees (pid1FdLedger h) s := by
  have reached := inv.reached
  induction reached generalizing w with
  | boot _ loaded => exact agrees_boot loaded
  | @snoc pre before d after es _ step ih =>
    let edge : Edge := ⟨before,d,after,es⟩
    obtain ⟨v,raw⟩ := inv.prefix pre.length edge (by simp [edge])
    have prior : Invariant installed pre before v := by simpa only [List.take_left] using raw
    have earlier : ∀ e ∈ pre, MachineInv e.before :=
      fun e mem => archive e (List.mem_append_left _ mem)
    have machine : MachineInv before := archive edge (by simp [edge])
    apply agrees_step prior machine step _ (ih prior earlier)
    intro skipped kind
    exact frame prior machine step kind
      (noPid1FdCompletion_of_fdReply (e := edge) machine skipped) earlier

theorem ledgerAgrees_of_history {h s w} (inv : Invariant installed h s w)
    (archive : ∀ e ∈ h, MachineInv e.before) : Agrees (pid1FdLedger h) s :=
  archivedFrame.ledgerAgrees inv archive

end ProvableZdr.Gate.Proof.Sub.Pid1Table
