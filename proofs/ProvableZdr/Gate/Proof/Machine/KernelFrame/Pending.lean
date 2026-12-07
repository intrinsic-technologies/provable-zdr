import ProvableZdr.Gate.Proof.Machine.Pid1Init
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The saved pending syscall entry, independent of the CPU's current selection. -/
def pid1Entry (k : KernelData) := (k.task? pid1).bind (·.phase.syscallEntry?)

theorem pid1Entry_of_tasks {k u : KernelData} (same : u.tasks = k.tasks) : pid1Entry u = pid1Entry k := by
  simp only [pid1Entry, KernelData.task?, same]

theorem pid1Entry_set_other (k : KernelData) {id : Tid} (t : Task) (ne : id ≠ pid1) :
    pid1Entry (k.setTask id t) = pid1Entry k := by
  simp only [pid1Entry, task?_setTask, ite_eq_right ne]

theorem pid1Entry_modify_other (k : KernelData) {id : Tid} (f : Task → Task) (ne : id ≠ pid1) :
    pid1Entry (k.modifyTask id f) = pid1Entry k := by
  simp only [pid1Entry, task?_modifyTask, ite_eq_right ne]

theorem pid1Entry_modify (k : KernelData) (id : Tid) (f : Task → Task) (ph : ∀ t, (f t).phase = t.phase) :
    pid1Entry (k.modifyTask id f) = pid1Entry k := by
  simp only [pid1Entry, task?_modifyTask]
  split
  · rename_i same
    subst id
    cases k.task? pid1 <;> simp [ph]
  · rfl

theorem pid1Entry_reap (k : KernelData) (pid : ProcessId) : pid1Entry (k.reapProcess pid) = pid1Entry k := by
  simp only [pid1Entry, KernelData.reapProcess, KernelData.task?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
  cases row : k.tasks[pid1]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, Option.bind_some]
    split
    · rename_i _ _ _ _ blocked
      rw [blocked]
      split <;> simp [blocked, Task.Phase.syscallEntry?]
    · rfl

set_option maxHeartbeats 1400000 in
theorem pid1Entry_groupExit {k : KernelData} {pid : ProcessId} (proc : Process) (status : ExitStatus)
    (init : ∀ t, k.task? pid1 = some t → t.process = .namespaceInit) (other : pid ≠ .namespaceInit) :
    pid1Entry (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) = pid1Entry k := by
  let st := proc.groupExit.getD status
  let prepared := { k with
    pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == pid) }
  let marked := prepared.modifyProcess pid fun p => {p with groupExit := some st}
  change pid1Entry ((k.threadsInOrder pid).foldl
    (fun v x => Syscalls.Exit.beginThread v x.1 x.2 st false) marked) = pid1Entry k
  apply List.foldlRecOn (motive := fun v => pid1Entry v = pid1Entry k) _ _ (show pid1Entry marked = pid1Entry k from rfl)
  rintro v before ⟨id,t⟩ member
  have off : id ≠ pid1 := InitSame.thread_ne_init init other member
  have retarget := Procs.retarget_invariant (fun v => pid1Entry v = pid1Entry k)
    (fun v id held => (pid1Entry_modify v id (fun t => {t with sharedSignalWake := true}) (fun _ => rfl)).trans held) v id t (~~~t.blockedSignals) before
  unfold Syscalls.Exit.beginThread
  simp only [Id.run]
  split
  · exact before
  · have update (f : Task → Task) : pid1Entry ((v.retargetSignals id t (~~~t.blockedSignals)).modifyTask id f) =
        pid1Entry k := (pid1Entry_modify_other _ f off).trans retarget
    repeat' first | apply update | split

end ProvableZdr.Gate.Proof.KernelFrame
