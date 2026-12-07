import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.CredentialCompletion
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

open Sub.KfFields
variable {tracked : Tid}
local notation "Kept" => TaskCredentials tracked

/-- Generalization of Pid1Credentials.of_tasks to an arbitrary tracked row. -/
theorem of_tasks {k u : KernelData} (eq : u.tasks = k.tasks) : Kept k u := by
  simp only [TaskCredentials,KernelData.task?,eq]

/-- Reaping can retire an exact-PID wait by rewriting its phase. -/
theorem reap (k : KernelData) (pid : ProcessId) : Kept k (k.reapProcess pid) := by
  simp only [TaskCredentials,KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases row : k.tasks[tracked]? with
  | none => rfl
  | some task =>
    simp only [Option.map_some]
    repeat' first | rfl | split

instance (base : KernelData) : RetryWalk.BodyEdits (Kept base) where
  tables old rows _ _ _ _ _ _ _ := Eq.trans (of_tasks rows) old
  task old row _ _ _ _ same _ := Eq.trans (set row same) old
  stores old edit := by cases Procs.MemoryFrame.of_stores edit; exact old
  queue tid info old := Eq.trans (modified _ tid _ (fun _ => rfl)) old
  fatal pid proc status old _ := Eq.trans (Pid1Credentials.groupExit _ pid proc status _ tracked) old
  reap {k} pid parent total old := Eq.trans (reap k pid) old
  grow _ old := by unfold StackGrowth.grow; split <;> exact old

instance (base : KernelData) : RetryWalk.ReleaseTables (Kept base) where
  tables old rows _ _ _ _ _ := Eq.trans (of_tasks rows) old

theorem resume {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Kept s.external u.external :=
  TaskRetry.preserve (F := Kept s.external) mi rfl step

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.CredentialLifetime
