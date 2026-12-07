import ProvableZdr.Gate.Proof.Machine.ProcessHandlers
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- Updating process accounting or limits keeps the live group, its parent and its dispositions. -/
theorem HandlerState.modifyProcess {k child} (old : HandlerState child k) (pid : ProcessId) (f : Process → Process)
    (kept : ∀ p, ProcStaged (f p) p) (actions : ∀ p, (f p).signalActions = p.signalActions) :
    HandlerState child (k.modifyProcess pid f) := by
  let u := k.modifyProcess pid f
  have st : Staged k u := (Staged.refl old.facts.tasks).modifyProcess pid f kept
  have observed {α : Type} (read : Process → α) (h : ∀ p, read (f p) = read p) (q : ProcessId) :
      (u.process? q).map read = (k.process? q).map read := by
    rw [process?_modifyProcess]
    split
    · subst q; simp only [Option.map_map, Function.comp_def, h]
    · rfl
  have members (q : ProcessId) (mem : q ∈ u.processes) : q ∈ k.processes := by
    obtain ⟨p, row⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_, found, _⟩ := st.records q p row
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found)
  have facts := old.facts
  have live (q : ProcessId) : (u.process? q).any (·.exitStatus.isNone) = (k.process? q).any (·.exitStatus.isNone) := by
    have result := observed (·.exitStatus.isNone) (fun p => by rw [exit_isNone, (kept p).leader, ← exit_isNone]) q
    cases a : u.process? q <;> cases b : k.process? q <;>
      simpa [a, b] using congrArg (·.getD false) result
  have valid : u.tasksValid = true := by
    unfold KernelData.tasksValid
    simp only [live]
    exact facts.tasks
  have groups : u.processesValid = true :=
    processesValid_refine facts.groups facts.noNotification st.taskProc rfl
      (observed (·.pidIdentity) (fun p => (kept p).identity)) rfl
      (fun q a hit => by obtain ⟨b, row, rel⟩ := st.records q a hit; exact ⟨b, row, rel.toProcRefines⟩)
  have fork : NoChildAtFork u := by
    intro call _ nr
    have found : k.task? pid1 = some call.task := Option.get_mem call.present
    have phase : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
    obtain ⟨c, hit, _, e⟩ := pendingSyscall?_of (k := k) call.selected found (show call.task.phase = .syscall call.entry by
      cases ph : call.task.phase <;> simp_all [Task.Phase.syscallEntry?])
    exact (facts.fork c hit (by rw [e]; exact nr)).of_domains (fun _ m => m) members
  refine ⟨⟨facts.domain.of_domains (fun _ m => m) members, valid, groups, fork, ?_, facts.leaders.of_tables rfl,
    facts.noNotification, ?_, facts.waits.of_tasks rfl⟩, ⟨old.noKvm.files, old.noKvm.vms⟩,
    ⟨old.ready.root, old.ready.init, ?_⟩, old.empty⟩
  · intro q a got other
    obtain ⟨b, row, rel⟩ := st.records q a got
    exact rel.parentThread.trans (facts.parents q b row other)
  · exact facts.initParent.of_records fun p hit => by
      obtain ⟨b, row, rel⟩ := st.records _ p hit
      exact ⟨b, row, rel.parentThread⟩
  · intro q a hit sig
    rw [process?_modifyProcess] at hit
    split at hit
    · obtain ⟨b, row, rfl⟩ := Option.map_eq_some_iff.mp hit
      simpa only [Process.action, actions] using old.ready.actions _ b row sig
    · exact old.ready.actions q a hit sig

end ProvableZdr.Gate.Proof.Procs
