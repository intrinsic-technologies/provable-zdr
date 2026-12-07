import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs

/-- The fd in a pending pre-exec write is the status writer of this fork. -/
def ChildWriteFd : Prop :=
  ∀ {h s w tid}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    childExecutable s tid ≠ some 4 → ∀ {pre f tail p ph}, h = pre ++ f :: tail →
    Extra.ChildTrack.Birth pre f tid p →
    Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p f.after tail ph s →
    ∀ (call : KernelData.PendingSyscall s.external tid), Engine.syscallNumber call.entry.context = 1 →
      ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat = p.statusFd

/-- A resumable pre-exec child is in a setup or reporter row. -/
theorem setupRow_of_resumable {s : KernelState} {tid : Tid} {p : Extra.ChildTrack.AttemptChannels}
    {start : KernelState} {tail : List Edge} {ph : Extra.ChildTrack.Phase}
    (walk : Extra.ChildTrack.Walk Extra.ChildTrack.rules tid p start tail ph s)
    (gate : childExecutable s tid ≠ some 4) {r : Extra.Resume} (resumable : Extra.taskResume? s tid = some r) :
    ∃ j, Extra.ChildTrack.SetupRow s tid p j := by
  have held := walk.last
  cases ph with
  | setup j => exact ⟨j, held.2⟩
  | reporter j => exact ⟨j, held.2.1⟩
  | engine => exact (gate held.2).elim
  | engineExit | loaderDeath | killed | reporterExit =>
    have none : Extra.taskResume? s tid = none := held.2
    rw [none] at resumable; cases resumable
  | retired =>
    have gone : s.external.task? tid = none := held.2
    simp [Extra.taskResume?, gone] at resumable

/-- Descriptor lookup records the requested number in the returned context. -/
theorem descriptorContext_some {k : KernelData} {table : FileTable} {fd : Nat} {c c' : Context}
    {d : LinuxUser.Syscalls.Files.DescriptorContext k table}
    (ran : (LinuxUser.Syscalls.Files.descriptorContext? k table fd).run c = .ok (some d, c')) :
    d.descriptor = fd := by
  unfold LinuxUser.Syscalls.Files.descriptorContext? at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases ran; rfl

end ProvableZdr.Gate.Proof.KfSigkill
