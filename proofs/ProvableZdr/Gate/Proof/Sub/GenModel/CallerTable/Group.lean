import ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable.Exit

/-! # `exit_group` (231) and the fatal exit of a group

Both commit the exit of a group other than namespace init's (`From.commitGroup`) and run exit
stages, each on a thread with exit work (`From.runStages`). -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Files
open ProvableZdr.Gate.Proof

variable {T : FileTableId}

macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible refine From.commitGroup (by assumption) _)
macro_rules
  | `(tactic| ctwalk_lemma) => `(tactic| with_reducible exact From.runStages _ _ _)

/-- The fatal exit of a group other than namespace init's. -/
theorem From.fatal {origin : KernelData} {pid : ProcessId} (ne : pid ≠ .namespaceInit)
    (status : ExitStatus) : Walk.From (Kept T .namespaceInit) origin (Exit.fatal pid status) := by
  unfold Exit.fatal
  repeat' ctwalk

theorem group_walk {origin : KernelData} (ap : Apart T .namespaceInit origin) (status : BitVec 32) :
    Walk.From (Kept T .namespaceInit) origin (Exit.group status) := by
  unfold Exit.group
  repeat' ctwalk

/-- `exit_group` (231). -/
theorem kept_exitGroup {k : KernelData} {raw : RawArguments} {answers cpu r}
    (ap : Apart T .namespaceInit k) (ran : Syscalls.execute k 231 raw answers cpu = .ok r) :
    Kept T .namespaceInit k r.kernel :=
  dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl
    (Walk.From.growing Kept.grow (group_walk ap _)) ran

end ProvableZdr.Gate.Proof.Sub.GenModel.CallerTable
