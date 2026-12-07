import ProvableZdr.Gate.Proof.Machine.ProcessExitStages
import LinuxUserProofs.VM.ExitStaged

namespace ProvableZdr.Gate.Proof.Procs.ExitGroupCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- Gate tasks are all group leaders. The selected task therefore constitutes
the entire member list seen by do_group_exit. -/
theorem members {k : KernelData} {tid task} (leaders : TaskLeaders k) (found : k.task? tid = some task) :
    k.threadsInOrder task.process = [(tid, task)] := by
  let bs := k.tasks.toList.filter fun (p : Tid × Task) => p.2.process == task.process
  have own : (tid, task) ∈ bs := List.mem_filter.mpr ⟨Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found,
    beq_self_eq_true _⟩
  have only : ∀ p ∈ bs, p = (tid, task) := by
    rintro ⟨id, t⟩ hit
    obtain ⟨listed, grouped⟩ := List.mem_filter.mp hit
    have row : k.task? id = some t := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have ids := ((leaders id t row).symm.trans (beq_iff_eq.mp grouped)).trans (leaders tid task found)
    obtain rfl : id = tid := congrArg ProcessId.leaderTid ids
    exact congrArg (fun y => (id,y)) (Option.some.inj (row.symm.trans found))
  have distinct : bs.Pairwise (fun a b => compare a.1 b.1 ≠ .eq) :=
    k.tasks.distinct_keys_toList.filter _
  have single : bs = [(tid, task)] := by
    cases eq : bs with
    | nil => rw [eq] at own; cases own
    | cons p ps =>
      have one := only p (eq ▸ List.mem_cons_self ..)
      cases ps with
      | nil => rw [one]
      | cons x xs =>
        have two := only x (eq ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [eq, one, two] at distinct
        exact ((List.pairwise_cons.mp distinct).1 _ (List.mem_cons_self ..) (by simp)).elim
  change bs.mergeSort _ = _
  simp [single]

private theorem initRows {k : KernelData} {tid task} (off : tid ≠ pid1) (other : task.process ≠ .namespaceInit)
    (solo : k.threadsInOrder task.process = [(tid, task)]) (p : Process) (status : ExitStatus) :
    let u := VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process)
    u.task? pid1 = k.task? pid1 ∧ u.process? .namespaceInit = k.process? .namespaceInit := by
  let filtered := {k with pendingExecs := k.pendingExecs.filter fun t _ => !(k.task? t).any (fun (member : Task) => member.process == task.process)}
  let actual := p.groupExit.getD status
  let marked := filtered.modifyProcess task.process (fun g => {g with groupExit := some actual})
  have same : marked.process? .namespaceInit = k.process? .namespaceInit := by
    unfold marked
    rw [process?_modifyProcess, ite_eq_right other]
    rfl
  have noWake := (privconst% LinuxUserProofs.VM.ExitStaged LinuxUserProofs.VM.retargetSignals_lone)
    (k := marked) (task := task) (t := tid) (member := task) (show marked.threadsInOrder task.process = _ from solo)
    (~~~task.blockedSignals)
  unfold VM.startGroupExitMembers
  rw [solo]
  change (Exit.beginThread marked tid task actual false).task? pid1 = k.task? pid1 ∧
    (Exit.beginThread marked tid task actual false).process? .namespaceInit = k.process? .namespaceInit
  unfold Exit.beginThread
  simp only [Id.run]
  split
  · exact ⟨rfl, same⟩
  · simp only [noWake]
    have final (f : Task → Task) :
        let saved := marked.modifyTask tid f
        let next := if !saved.onlyLiveThread tid task.process then saved else
          saved.modifyProcess task.process (fun g => {g with groupExit := g.groupExit <|> some actual})
        next.task? pid1 = k.task? pid1 ∧ next.process? .namespaceInit = k.process? .namespaceInit := by
      dsimp only
      have taskRow : (marked.modifyTask tid f).task? pid1 = k.task? pid1 := by
        rw [task?_modifyTask, ite_eq_right off]; rfl
      split
      · exact ⟨taskRow, same⟩
      · refine ⟨taskRow, ?_⟩
        rw [process?_modifyProcess, ite_eq_right other]
        exact same
    exact final _

theorem commit {ctx last : Context} {tid task status ids} {child} (s : Active child ctx.kernel)
    (found : ctx.kernel.task? tid = some task) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup)
      task.process status).run ctx = .ok (ids,last)) : Active child {last.kernel with current := none} := by
  have ready := (Departs.commitGroup ran).2.ready s.handler.ready
  have copy := (Files.commit_group_frame ran).2
  have net : OnlyVsockSockets last.kernel := fun id sock hit => s.sockets id sock (by
    simpa only [KernelData.socket?, copy.sockets] using hit)
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases group : ctx.kernel.process? task.process with
  | none => rw [group] at ran; contradiction
  | some p =>
    rw [group] at ran
    cases ran
    let k := ctx.kernel
    let u := VM.startGroupExitMembers k task.process p status (k.threadsInOrder task.process)
    change Active child u
    have solo := members s.handler.facts.leaders found
    have snap : ∀ x ∈ k.threadsInOrder task.process, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec := by
      intro x mem
      rw [solo] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨found, s.handler.facts.noExec_of_empty s.handler.empty found⟩
    have other : task.process ≠ .namespaceInit := fun eq => off
      (congrArg ProcessId.leaderTid ((s.handler.facts.leaders _ _ found).symm.trans eq))
    obtain ⟨initTask, initGroup⟩ := initRows off other solo p status
    have st := Staged.groupExit s.handler.facts.tasks task.process p status (k.threadsInOrder task.process) snap
    have rest := st.rest
    simp only [restView, Prod.mk.injEq] at rest
    have files : u.openFiles = k.openFiles := rest.2.2.2.2.1
    have kvm : u.drivers.kvm = k.drivers.kvm := rest.2.2.2.2.2.1
    apply s.rows (u := u) _ (fun id sock hit => net id sock hit) initTask initGroup
    refine ⟨s.handler.facts.groupExit _ p status _ snap (fun _ _ row _ => s.handler.facts.noExec_of_empty s.handler.empty row),
      ⟨?_, ?_⟩, ⟨ready.root, ready.init, ready.actions⟩, ?_⟩
    · intro id f row
      exact s.handler.noKvm.files id f (files ▸ row)
    · change u.drivers.kvm.vms.toList = []; rw [kvm]; exact s.handler.noKvm.vms
    · change (VM.startGroupExitMembers k task.process p status _).pendingExecs.isEmpty = true
      rw [groupExit_execs, Std.TreeMap.isEmpty_filter_iff]
      exact fun key mem => (Std.TreeMap.isEmpty_iff_forall_not_mem.mp s.handler.empty key mem).elim

end ProvableZdr.Gate.Proof.Procs.ExitGroupCall
