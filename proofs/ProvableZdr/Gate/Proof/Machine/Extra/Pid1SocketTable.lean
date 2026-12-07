import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketOrdinary
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorRelease
import ProvableZdr.Gate.Proof.Machine.ProcessReap

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Procs

/-- A child transition keeps init's table and cannot give another task its ID. -/
def Pinned (id : FileTableId) (table : FileTable) (k : KernelData) : Prop :=
  (k.task? pid1).map Task.fileTable = some id ∧ k.fileTable? id = some table ∧
    ∀ tid t, tid ≠ pid1 → k.task? tid = some t → t.fileTable ≠ id

namespace Pinned
variable {k u : KernelData} {id : FileTableId} {table : FileTable}

theorem source {s : KernelState} (mi : MachineInv s) {t : Task} (found : s.external.task? pid1 = some t)
    (tab : s.external.fileTable? t.fileTable = some table) : Pinned t.fileTable table s.external :=
  ⟨by simp [found],tab,fun tid task off hit => mi.childFds.own tid task t off hit found⟩

theorem of_rows (h : Pinned id table k)
    (row : (u.task? pid1).map Task.fileTable = (k.task? pid1).map Task.fileTable)
    (other : ∀ tid t, tid ≠ pid1 → u.task? tid = some t →
      ∃ old, k.task? tid = some old ∧ t.fileTable = old.fileTable)
    (tab : u.fileTable? id = k.fileTable? id) : Pinned id table u :=
  ⟨row.trans h.1,tab.trans h.2.1,by
    intro tid t off found
    obtain ⟨old,hit,eq⟩ := other tid t off found
    exact eq ▸ h.2.2 tid old off hit⟩

theorem same (h : Pinned id table k) (tasks : u.tasks = k.tasks)
    (tab : u.fileTable? id = k.fileTable? id) : Pinned id table u :=
  h.of_rows (by simp only [KernelData.task?,tasks])
    (fun _ t _ found => ⟨t,by simpa only [KernelData.task?,tasks] using found,rfl⟩) tab

theorem modify (h : Pinned id table k) (tid : Tid) (f : Task → Task)
    (same : ∀ t, (f t).fileTable = t.fileTable) : Pinned id table (k.modifyTask tid f) := by
  apply h.of_rows (u := k.modifyTask tid f) _ _ rfl
  · rw [Procs.task?_modifyTask]
    split
    · subst tid
      cases k.task? pid1 <;> simp only [Option.map_none,Option.map_some,same]
    · rfl
  · intro key t _ found
    rw [Procs.task?_modifyTask] at found
    split at found
    · subst key
      obtain ⟨old,was,rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨old,was,same old⟩
    · exact ⟨t,found,rfl⟩

theorem release {task : Task} {es} (h : Pinned id table k) (distinct : task.fileTable ≠ id)
    (free : VM.NoKvm k) (net : OnlyVsockSockets k)
    (ok : k.releaseDepartedE [task] = .ok (u,es)) : Pinned id table u :=
  h.same (release_spaces free net ok).tasks (release_other_table free net distinct ok).table

private theorem reap_table (pid : ProcessId) (t : Task) :
    ((privconst% ProvableZdr.Gate.Proof.Machine.ProcessReap ProvableZdr.Gate.Proof.Procs.afterReap) pid t).fileTable =
      t.fileTable := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `ProvableZdr.Gate.Proof.Machine.ProcessReap `ProvableZdr.Gate.Proof.Procs.afterReap))))
  split <;> first | rfl | (split <;> rfl)

theorem reap (h : Pinned id table k) (pid : ProcessId) : Pinned id table (k.reapProcess pid) := by
  apply h.of_rows (u := k.reapProcess pid) _ _ rfl
  · rw [(privconst% ProvableZdr.Gate.Proof.Machine.ProcessReap ProvableZdr.Gate.Proof.Procs.reap_task)]
    cases k.task? pid1 <;> simp only [Option.map_none,Option.map_some,reap_table]
  · intro key t _ got
    rw [(privconst% ProvableZdr.Gate.Proof.Machine.ProcessReap ProvableZdr.Gate.Proof.Procs.reap_task)] at got
    obtain ⟨old,was,rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨old,was,reap_table ..⟩

theorem retire (h : Pinned id table k) {tid} (off : tid ≠ pid1) (ret : Retirement k u tid) :
    Pinned id table u := by
  apply h.of_rows _ _ _
  · rw [ret.task,ite_eq_right off]
  · intro key t _ hit
    rw [ret.task] at hit
    split at hit <;> first | contradiction | exact ⟨_,hit,rfl⟩
  · have rest := ret.rest
    simp only [restView,Prod.mk.injEq] at rest
    simp only [KernelData.fileTable?,rest.2.1]

end Pinned

theorem of_pinned {s : KernelState} {u : KernelData} (prior : Holds s.external) (mi : MachineInv s)
    (files : SocketBack s.external u)
    (keeps : ∀ id table, Pinned id table s.external → Pinned id table u) : Holds u := by
  apply of_slots prior files
  intro fd id atFd
  simp only [slot,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at atFd ⊢
  obtain ⟨t,row,tb,tab,e,entry,rfl⟩ := atFd
  have frame := keeps _ _ (Pinned.source mi row tab)
  obtain ⟨new,now,table⟩ := Option.map_eq_some_iff.mp frame.1
  exact ⟨new,now,tb,table.symm ▸ frame.2.1,e,entry,rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
