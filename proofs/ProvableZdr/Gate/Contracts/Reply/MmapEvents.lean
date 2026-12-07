import ProvableZdr.Gate.Contracts.Reply.HandlerEvents
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files HandlerEvents
open Memory.Mmap

private theorem keepMappingRoute {k tab} (d : DescriptorContext k tab) {method}
    (routed : FileOperations.mmapRoute d = .method method) (req) : KeepsEvents (method req) := by
  unfold FileOperations.mmapRoute at routed
  generalize eq : d.openFile.target = target at routed
  cases target <;> try contradiction
  case driver file =>
    injection routed with same
    subst method
    cases file with
    | null _ | nsm _ => apply keepPure
    | kvm object =>
      cases object <;> try apply keepPure
      simp only [DriverFile.mapping]
      rename_i vcpu
      have read : KeepsEvents (Kvm.vcpuMapping vcpu req) := by
        unfold Kvm.vcpuMapping
        repeat' handler_event_step
      intro ctx v last ran
      rw [StateT.run_map] at ran
      cases seen : (Kvm.vcpuMapping vcpu req).run ctx with
      | error err => rw [seen] at ran; contradiction
      | ok pair => obtain ⟨v,m⟩ := pair; rw [seen] at ran; cases ran; exact read seen

set_option maxHeartbeats 4000000 in
private theorem keepMmap (args : Arguments) : KeepsEvents (Memory.Mmap.execute args) := by
  have choice (space minAddr args form) : KeepsEvents (Choice.read space minAddr args form) := by
    unfold Choice.read
    repeat' handler_event_step
  have desc (k tab fd) : KeepsEvents (descriptorContext? k tab fd) := by
    unfold descriptorContext?
    repeat' handler_event_step
  have src (k tab args) : KeepsEvents (Source.resolve k tab args) := by
    unfold Source.resolve
    repeat' first | apply desc | handler_event_step
  have pop (args n) : KeepsEvents (PopulatedCount.read args n) := by
    intro ctx v last ran
    unfold PopulatedCount.read at ran
    cases yes : populatesCopies args <;> simp only [yes,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at ran
    · cases ran; rfl
    · obtain ⟨a,mid,got,tail⟩ := Attempt.run_bind_ok ran
      cases a <;> try contradiction
      rename_i pages
      simp only [PopulatedCount] at tail
      try dsimp only at tail
      by_cases ok : pages ≤ n
      · with_unfolding_all rw [dif_pos ok] at tail
        cases tail; exact keepAnswer got
      · with_unfolding_all rw [dif_neg ok] at tail
        contradiction
  have withoutDriver {k tab} (d : DescriptorContext k tab) : KeepsEvents (executeDriverWithoutMmap args d) := by
    unfold executeDriverWithoutMmap getCurrentTask
    repeat' first | apply keepSpace | apply choice | apply keepEffect | handler_event_step
  have driver (f n m) : KeepsEvents (executeDriverMapping args f n m) := by
    unfold executeDriverMapping getCurrentTask
    repeat' first | apply keepSpace | apply choice | apply keepEffect | handler_event_step
  have file : KeepsEvents (executeFile args) := by
    unfold executeFile getFileTable getCurrentTask
    -- Split the leading `if` before `dsimp only` inlines the join points: on the inlined term
    -- `split` exceeds simp's step limit.
    split <;> repeat' first | apply keepSpace | apply choice | apply keepEffect | apply src | apply pop | handler_event_step
  unfold Memory.Mmap.execute getFileTable getCurrentTask
  repeat' first
    | apply keepSpace
    | apply desc
    | apply choice
    | apply keepEffect
    | apply driver
    | apply withoutDriver
    | exact file
    | (intros; exact keepMappingRoute _ (by assumption) _ (by assumption))
    | handler_event_step

/-- Anonymous, file-backed and driver memory mappings leave the syscall event list empty. -/
theorem mmap_reply_events {h s w u es answers args} {r : Result}
    (inv : Invariant installed h s w)
    (ran : Syscalls.execute s.external 9 args answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) : es = [] := by
  have route : catalog.lookup 9 = some (Handler.returning fun raw => Memory.Mmap.execute (Arguments.decode raw)) := rfl
  have frame := (SetterFrame.MmapCall.dispatch ran).1.tasks pid1
  obtain ⟨_,found,_⟩ := inv.endpoint.pid1Process.task
  have off := (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.off_of_signal_view) found
    (inv.endpoint.pid1Quiet.not_pending found) frame
  apply returning_reply_events _ route _ ran done_
  · intro t got
    simpa [got] using off
  · apply keepMmap

end ProvableZdr.Gate.Contracts.Reply
