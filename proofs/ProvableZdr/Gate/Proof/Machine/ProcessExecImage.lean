import ProvableZdr.Gate.Proof.Machine.ProcessExecTables
import ProvableZdr.Gate.Proof.Machine.ProcessGroups
import ProvableZdr.Gate.Proof.MachineProcsTrap

namespace ProvableZdr.Gate.Proof.Procs.ExecCall
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

theorem resource_keys {k : KernelData} {tid t e} (valid : k.tasksValid = true)
    (found : k.task? tid = some t) (ph : t.phase = .syscall e) :
    (k.spaces.contains t.space && k.fileTables.contains t.fileTable && k.fsContexts.contains t.fsContext) = true := by
  have v := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (tid,t)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at v
  simpa [Task.holdsResources, Task.exitWork, ph] using v.1.1.1.1.2

private theorem activeLeader {k : KernelData} {proc : Process} {t : Task} {tid : Tid}
    (valid : k.processesValid = true) (p : k.process? t.process = some proc)
    (leader : t.process.leaderTid = tid) (found : k.task? tid = some t) : proc.exitedLeader = none := by
  have v := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 (t.process,proc)
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr p)
  simp only [Bool.and_eq_true, leader, found, beq_self_eq_true, true_and] at v
  exact Option.isNone_iff_eq_none.mp v.1.1.2

private theorem replace {k u : KernelData} {tid a b child g g'} (h : HandlerState child k)
    (found : k.task? tid = some a) (off : tid ≠ pid1) (current : u.current = some tid)
    (was : k.process? a.process = some g) (rel : ProcStaged g' g)
    (lookup : ∀ key, u.task? key = if tid = key then some b else k.task? key)
    (groups : ∀ q, u.process? q = if a.process = q then some g' else k.process? q)
    (group : b.process = a.process) (reaper : u.namespaceReaper = k.namespaceReaper)
    (next : u.nextPidIdentity = k.nextPidIdentity) (quiet : u.notifyingChild = k.notifyingChild)
    (empty : u.pendingExecs.isEmpty = true) (files : u.openFiles = k.openFiles) (vms : u.drivers.kvm = k.drivers.kvm)
    (host : u.hostFacts = k.hostFacts)
    (actions : ∀ sig, (g'.action sig).handler = Signal.SIG_DFL ∨ (g'.action sig).handler = Signal.SIG_IGN)
    (plain : b.phase = .user ∨ ∃ e, b.phase = .syscall e)
    (registered : b.rseq.all RseqRegistration.valid = true) (notify : (!b.rseqNotify || b.rseq.isSome) = true)
    (resources : (u.spaces.contains b.space && u.fileTables.contains b.fileTable && u.fsContexts.contains b.fsContext) = true)
    (other : ∀ key (t : Task), tid ≠ key → k.task? key = some t →
      (k.spaces.contains t.space && k.fileTables.contains t.fileTable && k.fsContexts.contains t.fsContext) = true →
      (u.spaces.contains t.space && u.fileTables.contains t.fileTable && u.fsContexts.contains t.fsContext) = true) :
    HandlerState child u := by
  have frame : Tables k u tid a b := by
    refine ⟨found, current, lookup, group, ?_, ?_, ?_, reaper, next, quiet, empty, files⟩
    · intro q p hit
      rw [groups] at hit
      split at hit
      · subst q; cases hit; exact ⟨g,was,rel⟩
      · exact ⟨p, hit, ⟨⟨rfl,rfl,id,id⟩,rfl,rfl⟩⟩
    · intro q
      rw [groups]
      split
      · subst q; rw [was]; simp only [Option.any_some, exit_isNone, rel.leader]; exact id
      · exact id
    · intro q
      rw [groups]
      split
      · subst q; simp only [was, Option.map_some, rel.identity]
      · rfl
  refine ⟨frame.facts h off plain registered notify resources other,
    ⟨fun id f hit => h.noKvm.files id f (files ▸ hit), ?_⟩,
    ⟨host ▸ h.ready.root, ?_, ?_⟩, empty⟩
  · change u.drivers.kvm.vms.toList = []; rw [vms]; exact h.noKvm.vms
  · rw [lookup, ite_eq_right off]; exact h.ready.init
  · intro q p hit
    rw [groups] at hit
    split at hit
    · cases hit; exact actions
    · exact h.ready.actions q p hit

/-- Resetting the child's leader slot and signal target keeps the selected syscall
and the process table valid before the old image is cleaned up. -/
theorem beforeCleanup {k u : KernelData} {tid t e child} (h : HandlerState child k)
    (off : tid ≠ pid1) (row : k.task? tid = some t) (ph : t.phase = .syscall e)
    (curr : u.current = some tid)
    (tasks : u.tasks = (k.tasks.erase tid).insert tid {t with threadOrder := 0})
    (groups : u.processes = (k.modifyProcess t.process (fun p => {p with exitedLeader := none, signalTarget := none})).processes)
    (reaper : u.namespaceReaper = if t.process == .namespaceInit then tid else k.namespaceReaper)
    (execs : u.pendingExecs = k.pendingExecs.erase tid)
    (files : u.openFiles = k.openFiles) (vms : u.drivers.kvm = k.drivers.kvm) (host : u.hostFacts = k.hostFacts)
    (spaces : u.spaces = k.spaces) (tables : u.fileTables = k.fileTables) (fs : u.fsContexts = k.fsContexts)
    (next : u.nextPidIdentity = k.nextPidIdentity) (quiet : u.notifyingChild = k.notifyingChild) :
    HandlerState child u ∧ u.task? tid = some {t with threadOrder := 0} := by
  let b := {t with threadOrder := 0}
  have lookup (key : Tid) : u.task? key = if tid = key then some b else k.task? key := by
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
      Std.TreeMap.getElem?_erase, tid_compare_eq]
    split <;> rfl
  obtain ⟨p,was⟩ := row_process h.facts.tasks row
  have leader := congrArg ProcessId.leaderTid (h.facts.leaders tid t row)
  have saved := activeLeader h.facts.groups was leader row
  let g := {p with exitedLeader := none, signalTarget := none}
  have grp (q : ProcessId) : u.process? q = if t.process = q then some g else k.process? q := by
    change u.processes.get? q = _
    rw [groups]
    change (k.modifyProcess _ _).process? q = _
    rw [Procs.process?_modifyProcess, was]; rfl
  have diff : t.process ≠ .namespaceInit := fun eq => off (leader.symm.trans (congrArg ProcessId.leaderTid eq))
  have keys := resource_keys h.facts.tasks row ph
  have regs := row_rseq h.facts.tasks row
  refine ⟨replace (g' := g) h row off curr was ⟨⟨saved.symm, rfl, ?_, id⟩, rfl, rfl⟩ lookup grp rfl
    (by simpa [diff] using reaper) next quiet (execs ▸ execs_erase_isEmpty _ _ h.empty)
    files vms host (h.ready.actions _ p was) (.inr ⟨e,ph⟩) regs.1 regs.2
    (by simpa only [spaces, tables, fs] using keys) (fun _ _ _ _ => by simp only [spaces, tables, fs]; exact id),
    by rw [lookup, ite_eq_left rfl]⟩
  change p.exitStatus.isSome = true → g.exitStatus.isSome = true
  exact id

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- The new image installs a runnable child in newly populated descriptor and
address-space slots. Every other task can still resolve its existing resources. -/
theorem installed {k u : KernelData} {tid a b e child p p'} (h : HandlerState child k)
    (off : tid ≠ pid1) (row : k.task? tid = some a) (ph : a.phase = .syscall e)
    (was : k.process? a.process = some p) (curr : u.current = some tid)
    (tasks : u.tasks = k.tasks.insert tid b) (groups : u.processes = k.processes.insert a.process p')
    (rel : ProcStaged p' p) (group : b.process = a.process) (user : b.phase = .user)
    (fs : b.fsContext = a.fsContext) (regs : b.rseq = none) (flag : b.rseqNotify = false)
    (actions : ∀ sig, (p'.action sig).handler = Signal.SIG_DFL ∨ (p'.action sig).handler = Signal.SIG_IGN)
    (image : AddressSpace) (table : FileTable)
    (spaces : u.spaces = k.spaces.insert b.space image) (tables : u.fileTables = k.fileTables.insert b.fileTable table)
    (contexts : u.fsContexts = k.fsContexts) (files : u.openFiles = k.openFiles) (vms : u.drivers.kvm = k.drivers.kvm)
    (host : u.hostFacts = k.hostFacts) (reaper : u.namespaceReaper = k.namespaceReaper)
    (next : u.nextPidIdentity = k.nextPidIdentity) (quiet : u.notifyingChild = k.notifyingChild)
    (execs : u.pendingExecs = k.pendingExecs) : HandlerState child u := by
  have lookup (key : Tid) : u.task? key = if tid = key then some b else k.task? key := by
    simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, tid_compare_eq]
  have grp (q : ProcessId) : u.process? q = if a.process = q then some p' else k.process? q := by
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    simp only [KernelData.process?, groups, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq]
  apply replace h row off curr was rel lookup grp group reaper next quiet (execs ▸ h.empty) files vms host actions
    (.inl user) (by simp [regs]) (by simp [flag])
  · have keys := resource_keys h.facts.tasks row ph
    simp only [Bool.and_eq_true] at keys
    simp only [spaces,tables,contexts,Std.TreeMap.contains_insert,Std.ReflCmp.compare_self,beq_self_eq_true,
      Bool.true_or, Bool.true_and, fs, keys.2]
  · intro _ t _ _ prior
    simp only [Bool.and_eq_true] at prior
    simp only [spaces, tables, contexts, Std.TreeMap.contains_insert, prior.1.1, prior.1.2, prior.2,
      Bool.or_true, Bool.true_and]

end ProvableZdr.Gate.Proof.Procs.ExecCall
