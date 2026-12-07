import ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskRetry

namespace ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

theorem of_tasks_at (q : Tid) {k u : KernelData} (eq : u.tasks = k.tasks) : KeptAt q k u := by
  simp only [KeptAt,KernelData.task?,eq]

/-- Reaping can retire an exact-PID wait by rewriting its phase. -/
theorem reapAt (q : Tid) (k : KernelData) (pid : ProcessId) : KeptAt q k (k.reapProcess pid) := by
  simp only [KeptAt,KernelData.reapProcess,KernelData.task?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_map]
  cases row : k.tasks[q]? with
  | none => rfl
  | some task =>
    simp only [Option.map_some]
    repeat' first | rfl | split

instance bodyEditsAt (q : Tid) (base : KernelData) : RetryWalk.BodyEdits (KeptAt q base) where
  tables old rows _ _ _ _ _ _ _ := Eq.trans (of_tasks_at q rows) old
  task old row _ _ _ _ same _ := Eq.trans (setAt q row same) old
  stores old edit := by cases Procs.MemoryFrame.of_stores edit; exact old
  queue tid info old := Eq.trans (modifiedAt q _ tid _ (fun _ => rfl)) old
  fatal pid proc status old _ := Eq.trans (groupExit _ pid proc status _ q) old
  reap {k} pid parent total old := Eq.trans (reapAt q k pid) old
  grow _ old := by unfold StackGrowth.grow; split <;> exact old

instance releaseTablesAt (q : Tid) (base : KernelData) : RetryWalk.ReleaseTables (KeptAt q base) where
  tables old rows _ _ _ _ _ := Eq.trans (of_tasks_at q rows) old

theorem resumeAt (q : Tid) {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : KeptAt q s.external u.external :=
  TaskRetry.preserve (F := KeptAt q s.external) mi rfl step

theorem of_tasks {k u : KernelData} (eq : u.tasks = k.tasks) : Kept k u :=
  of_tasks_at pid1 eq

theorem reap (k : KernelData) (pid : ProcessId) : Kept k (k.reapProcess pid) :=
  reapAt pid1 k pid

instance (base : KernelData) : RetryWalk.BodyEdits (Kept base) := bodyEditsAt pid1 base
instance (base : KernelData) : RetryWalk.ReleaseTables (Kept base) := releaseTablesAt pid1 base

theorem resume {s u : KernelState} {tid answers es} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid answers) = .next u es) : Kept s.external u.external :=
  resumeAt pid1 mi step

end ProvableZdr.Gate.Proof.Sub.KfFields.Pid1Credentials
