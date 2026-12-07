import ProvableZdr.Gate.Proof.Sub.ChildExecPath.SwitchContexts

namespace ProvableZdr.Gate.Proof.Sub.PreExec
open Spec Spec.Gate LinuxUser Extra ChildExecPath

/-- The scheduler can rewind this child's interrupted entry using its actual syscall number. -/
def NormalAt (s : KernelState) (tid : Tid) : Prop :=
  ∀ task entry, s.external.task? tid = some task → task.phase ≠ .interrupted entry Syscalls.Errno.ERESTART_RESTARTBLOCK

theorem NormalAt.stored {s u tid} (source : NormalAt s tid) (kept : SwitchContext.StoredRows s tid u.external) :
    NormalAt u tid := by
  intro t e hit interrupted
  have row := kept t hit
  rw [interrupted] at row
  obtain ⟨_,before,was,phase⟩ := row
  exact source before e was phase

end ProvableZdr.Gate.Proof.Sub.PreExec
